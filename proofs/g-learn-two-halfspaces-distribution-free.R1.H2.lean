import OMAReductions.R_g_learn_two_halfspaces_distribution_free_R1
import Mathlib

/-!
Degree-2 Linearization and Fixed-Precision Ellipsoid Separator in FP

Proves `OMA.R_g_learn_two_halfspaces_distribution_free_R1.H2`:
Constructs polynomial-time routines `F, G` (in `FP`) and polynomial threshold `polyBound K d (n + B) <= r`
that handle sparse active negatives directly and otherwise enumerate intervals `[l, h]` with at least `r^3`
active negatives, running a fixed-point integer Khachiyan ellipsoid method in degree-2 feature space
`D = 1 + n + n^2` to recover a strict integer separating hyperplane fitting in `r` bits.
-/

-- Credit: @fullstackzach

/-! ## Part 1: Finite-Alphabet Polynomial-Time TM2 Library & `FP <-> IsPolyTime` Bridge -/
-- PolyTime TM2 library: Formal Conjectures, Robert Thomas Collins (MIT), and @istamenkovic
-- Adapted here to carry `∀ k, Finite (m.tm.Γ k)` through every combinator.

namespace OMA.TwoHalfH2.PT

open Computability

section BitstringEncodings

/-- A canonical encoding of a type as bitstrings (`List Bool`).

This is a class version of Mathlib's `Computability.Encoding`, specialized to the
alphabet `Bool`. -/
class BitstringEncoding α extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

/-- The encoding function of the canonical `BitstringEncoding` of `α`. -/
def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

/-- The decoding function of the canonical `BitstringEncoding` of `α`. -/
def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

/-- Decoding is a left inverse of encoding. -/
@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

theorem bitEncode_injective [BitstringEncoding α] :
    Function.Injective (bitEncode : α → List Bool) :=
  (toEncoding (α := α)).encode_injective

/-- Transport a `BitstringEncoding` along an injection `f` with left inverse `g`. -/
abbrev ofLeftInverse [BitstringEncoding β] (f : α → β) (g : β → Option α)
    (h : ∀ x, g (f x) = some x) : BitstringEncoding α where
  encode a := bitEncode (f a)
  decode l := (bitDecode l).bind g
  decode_encode a := by simp [h]

/-  Ground instances -/

/-- `ℕ` is encoded by its (little-endian) binary representation, as in
`Computability.encodeNat`. -/
instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

/-- `Bool` is encoded as a singleton bitstring. -/
instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

/-  Self-delimiting blocks

To concatenate encodings of multipartite data structures,
we need each piece to announce its own end.
`delimit` writes each payload bit `b` as `true :: b :: ·` and terminates with `false`;
`undelimit` parses one such block off the front of the input. -/

/-- Make a bitstring self-delimiting: each payload bit `b` becomes the two bits
`[true, b]`, and the block is terminated by `false`. -/
def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

/-- Parse one self-delimiting block from the front of the input, returning the payload
and the remaining input. -/
def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

/-- Parse a sequence of self-delimiting blocks, using `fuel` to bound the number of blocks.

This is the auxiliary, fuel-carrying implementation of `undelimitBlocks`; since every block
is nonempty, `input.length` is always enough fuel. -/
def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    -- `p.1` is the parsed block and `p.2` the remaining input; using projections rather than a
    -- pattern-matching lambda keeps the body free of matchers.
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

/-- Parse a sequence of self-delimiting blocks off the front of the input.

Since every block is nonempty, `input.length` bounds the number of blocks, so it always
suffices as fuel for `undelimitBlocksAux`. -/
def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-  Derived instances -/

/-- A pair is encoded as a self-delimiting block for the first component followed by the
encoding of the second. -/
instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

/-- A list is encoded as the concatenation of self-delimiting blocks for its elements. -/
instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

/-- A subtype inherits the encoding of the ambient type; decoding additionally checks the
defining predicate. -/
abbrev ofSubtype {p : α → Prop} [BitstringEncoding α] [DecidablePred p] :
    BitstringEncoding (Subtype p) where
  encode x := bitEncode x.val
  decode input := (bitDecode input).bind fun a => if h : p a then some ⟨a, h⟩ else none
  decode_encode x := by simp [x.property]

/-- `ℕ+` is encoded as the subtype `{n : ℕ // 0 < n}` it is defined to be. -/
instance : BitstringEncoding ℕ+ :=
  ofSubtype (p := fun n : ℕ => 0 < n)

/-- `ℤ` is encoded via the pair `(n.toNat, (-n).toNat)` (one component is always `0`). -/
instance : BitstringEncoding ℤ :=
  ofLeftInverse (fun n : ℤ => (n.toNat, (-n).toNat))
    (fun p => some ((p.1 : ℤ) - (p.2 : ℤ))) (fun n => congrArg some (by dsimp only; omega))

/-- `ℚ` is encoded as its (reduced) numerator-denominator pair. -/
instance : BitstringEncoding ℚ :=
  ofLeftInverse (fun q : ℚ => (q.num, q.den))
    (fun p => some ((p.1 : ℚ) / (p.2 : ℚ))) (fun q => by simp [Rat.num_div_den])

end BitstringEncoding

end BitstringEncodings

open Computability Turing
namespace ComplexityTheory
def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) :=
  ∃ m : TM2ComputableInPolyTime ea.encode eb.encode f, ∀ k, Finite (m.tm.Γ k)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode, fun _ => inferInstanceAs (Finite Bool)⟩
end ComplexityTheory


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/429658331daccea06b9dd313aeff7900bbfc092d/proofs/Arxiv.2610.08796.exists_isPolyTime_bayesNash.R2.H2.R1.H1.R1.H3.lean
/-
MIT License

Copyright (c) 2026 Robert Thomas Collins and contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

section
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin
private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih
private lemma flip_bind_some {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl
private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]
private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)
private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, flip_bind_some] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega
private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]
private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]
private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)
private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)
private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]
/-- Deterministic tape transfers often agree on control and registers by reduction.
Only the finitely many stack contents require inspection. -/
private theorem stackAgreement {K Λ σ : Type*} {Γ : K → Type*} {x y : TM2.Cfg Γ Λ σ}
    (hl : x.l = y.l) (hv : x.var = y.var) (hs : ∀ i, x.stk i = y.stk i) :
    some x = some y := by
  cases x
  cases y
  simp_all
  exact funext hs

/-- Lifting a successful single step suffices to lift any successful finite run. -/
private theorem simulateSteps {X Y : Type*} {src : X → Option X} {dst : Y → Option Y}
    (embed : X → Y) (one : ∀ x y, src x = some y → dst (embed x) = some (embed y))
    {n : ℕ} {x y : X} (run : (flip bind src)^[n] (some x) = some y) :
    (flip bind dst)^[n] (some (embed x)) = some (embed y) := by
  induction n generalizing x with
  | zero => cases run; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,flip_bind_some] at run ⊢
    cases h : src x with
    | none => rw [h,iterate_bind_none] at run; cases run
    | some z => rw [one x z h]; exact ih (h ▸ run)

section
variable {K K' L L' V V' : Type} {Γ : K' → Type}
variable (slot : K → K') (label : L → L') (get : V' → V) (put : V' → V → V')
  (finish : TM2.Stmt Γ L' V')

/-- Embed a machine instruction into the larger register and stack space. -/
private def liftInstruction :
    TM2.Stmt (fun k => Γ (slot k)) L V → TM2.Stmt Γ L' V'
  | .push k f s => .push (slot k) (fun v => f (get v)) (liftInstruction s)
  | .peek k f s => .peek (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .pop k f s => .pop (slot k) (fun v o => put v (f (get v) o)) (liftInstruction s)
  | .load f s => .load (fun v => put v (f (get v))) (liftInstruction s)
  | .branch p s t => .branch (fun v => p (get v)) (liftInstruction s) (liftInstruction t)
  | .goto f => .goto (fun v => label (f (get v)))
  | .halt => finish

private theorem liftInstruction_correct [DecidableEq K] [DecidableEq K']
    (pack : V → V') (target : Option L → Option L')
    (mem : (∀ k, List (Γ (slot k))) → ∀ i, List (Γ i))
    (readVar : ∀ v, get (pack v) = v) (writeVar : ∀ v w, put (pack v) w = pack w)
    (readMem : ∀ s k, mem s (slot k) = s k)
    (writeMem : ∀ s k w, Function.update (mem s) (slot k) w = mem (Function.update s k w))
    (jump : ∀ l, target (some l) = some (label l))
    (stop : ∀ v s, TM2.stepAux finish (pack v) (mem s) = ⟨target none,pack v,mem s⟩)
    (q : TM2.Stmt (fun k => Γ (slot k)) L V) (v : V) (s : ∀ k, List (Γ (slot k))) :
    TM2.stepAux (liftInstruction slot label get put finish q) (pack v) (mem s) =
      (fun c : TM2.Cfg (fun k => Γ (slot k)) L V => ⟨target c.l,pack c.var,mem c.stk⟩)
        (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem] using ih v (Function.update s k (f v :: s k))
  | peek k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeVar] using ih (f v (s k).head?) s
  | pop k f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,readMem,writeMem,writeVar] using ih (f v (s k).head?) (Function.update s k (s k).tail)
  | load f q ih => simpa only [liftInstruction,TM2.stepAux,readVar,writeVar] using ih (f v) s
  | branch p q t ih jt =>
    simp only [liftInstruction,TM2.stepAux,readVar]
    cases p v <;> first | exact jt v s | exact ih v s
  | goto f => simp only [liftInstruction,TM2.stepAux,readVar,jump]
  | halt => exact stop v s
end

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)
private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩
/-- Read one symbol and push it to the accumulator on each transition. -/
private theorem reverseScan {X : Type} (step : X → Option X)
    (scan : List Bool → List Bool → X) (exit : List Bool → X)
    (empty : ∀ acc, step (scan [] acc) = some (exit acc))
    (next : ∀ b xs acc, step (scan (b::xs) acc) = some (scan xs (b::acc)))
    (xs acc : List Bool) :
    (flip bind step)^[xs.length+1] (some (scan xs acc)) = some (exit (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil,zero_add,Function.iterate_one,flip_bind_some]
    exact empty acc
  | cons b xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply,flip_bind_some,next,ih]
    simp [List.reverse_cons,List.append_assoc]
private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  apply reverseScan fstTM.step (fun xs acc => mkFstCfg (some 0) none (delimit xs ++ rest) acc) (fun acc => mkFstCfg (some 1) none rest acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  apply reverseScan fstTM.step (fun zs acc => mkFstCfg (some 2) none acc zs) (fun acc => mkFstCfg none none acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))
private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl
lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]
lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]
lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega
lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega
private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩
private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))
private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega
private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt
private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]
private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse
private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩
private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih]
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, flip_bind_some]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
private abbrev singletonTM (tag : Bool) : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (if tag then .push 0 (fun _ => false) (.push 0 (fun _ => false) (.push 0 (fun _ => true) (.push 0 (fun _ => false) (.goto (fun _ => 1))))) else .push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)
private abbrev mkSingCfg (tag : Bool) (l : Option (Fin 2)) (s0 s1 : List Bool) : (singletonTM tag).Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma sing_p0 (tag : Bool) (xs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[xs.length + 1] (some (mkSingCfg tag (some 0) xs acc)) =
      some (mkSingCfg tag (some 1) (false :: (if tag then [true,false,false] else [])) (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    change TM2.step (singletonTM tag).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    cases tag <;> simp only [Bool.false_eq_true, singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil,
      Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and] <;> funext i <;> fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 0) (b :: xs) acc) =
        some (mkSingCfg tag (some 0) xs (b :: acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]
private lemma sing_p1 (tag : Bool) (rs acc : List Bool) :
    (flip bind (singletonTM tag).step)^[rs.length + 1] (some (mkSingCfg tag (some 1) acc rs)) =
      some (mkSingCfg tag none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b rs ih =>
    have hstep : (singletonTM tag).step (mkSingCfg tag (some 1) acc (b :: rs)) =
        some (mkSingCfg tag (some 1) (true :: b :: acc) rs) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih, delimitRevAux]
private theorem delimitedOutput {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tag : Bool) (f : α → β) (h : ∀ x, bitEncode (f x) = delimit (bitEncode x) ++ (if tag then [true,false,false] else [])) :
    IsPolyTime f := by
  refine ⟨{
    tm := singletonTM tag
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime (singletonTM tag) (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (f x))))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [h x]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (singletonTM tag) X = mkSingCfg tag (some 0) X [] := rfl
  have hhalt : mkSingCfg tag none (delimit X ++ (if tag then [true,false,false] else [])) [] = haltList (singletonTM tag) (delimit X ++ (if tag then [true,false,false] else [])) := rfl
  have hp0 := sing_p0 tag X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 tag X.reverse (false :: (if tag then [true,false,false] else []))
  rw [delimitRevAux_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans (singletonTM tag).step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega
theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) :=
  delimitedOutput false _ (fun x => by simp [bitEncode_singleton])
private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool
private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ
private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks
private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ :=
  liftInstruction (Γ:=C.fΓ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)
private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt
private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩
private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)
@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other
private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)
private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmI.K) (L:=C.tmI.Λ) (L':=C.FΛ) (V:=C.tmI.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inl k)) (fun k => Sum.inr (Sum.inl k)) (fun v => v.2.1) (fun v w => (v.1,w,v.2.2)) (.goto (fun _ => next))
    (fun v => (v1,v,v3)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inl i))) (C.mergeI baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | j | _) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vi Si
  refine run.trans ?_
  generalize TM2.stepAux q vi Si = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmI (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inl l)) = C.liftI (.inl 2) (C.tmI.m l)) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by

  refine simulateSteps (C.embedI (Sum.inl 2) v1 v3 baseStk) ?_ heval
  rintro ⟨_ | li,vi,Si⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other
private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)
private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  have run := liftInstruction_correct (Γ:=C.fΓ) (K:=C.tmS.K) (L:=C.tmS.Λ) (L':=C.FΛ) (V:=C.tmS.σ) (V':=C.Fσ) (fun k => Sum.inr (Sum.inr k)) (fun k => Sum.inr (Sum.inr k)) (fun v => v.2.2) (fun v w => (v.1,v.2.1,w)) (.goto (fun _ => next))
    (fun v => (v1,v2,v)) (fun l => match l with | none => some next | some i => some (Sum.inr (Sum.inr i))) (C.mergeS baseStk) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (by
      intro s k w
      funext i
      rcases i with (_ | _ | j) <;> simp) (fun _ => rfl) (fun _ _ => rfl) q vs Ss
  refine run.trans ?_
  generalize TM2.stepAux q vs Ss = cfg
  rcases cfg with ⟨_ | l,v,s⟩ <;> rfl
private lemma fold_sim_tmS (C : FoldData) (prog : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ)
    (body : ∀ l, prog (.inr (.inr l)) = C.liftS (.inl 9) (C.tmS.m l)) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind (TM2.step prog))^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by

  refine simulateSteps (C.embedS (Sum.inl 9) v1 v2 baseStk) ?_ heval
  rintro ⟨_ | ls,vs,Ss⟩ y h
  · cases h
  · cases h
    change some (TM2.stepAux (prog _) _ _) = _
    rw [body]
    exact congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
private abbrev Word := List Bool
private inductive PortBlock where
  | idle
  | input (bits : Word)
  | output (bits : Word)

private def PortBlock.stacks (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool) :
    PortBlock → ∀ k, List (M.Γ k)
  | .idle => fun _ => []
  | .input w => (initList M (w.map input.invFun)).stk
  | .output w => (haltList M (w.map output.invFun)).stk

private def FoldData.frame (C : FoldData) (pc : Option C.FΛ) (a b c d e : Word)
    (i s : PortBlock := .idle) : C.fTM.Cfg :=
  C.mkCfg pc C.initVar fun
    | .inl j => match j with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | .inr (.inl k) => i.stacks C.tmI C.inI C.outI k
    | .inr (.inr k) => s.stacks C.tmS C.inS C.outS k

/-- The saved words describe the caller's stacks while a block is transferred. -/
private inductive BlockPhase where
  | saveContext (tail : Word)
  | loadInit (tail context : Word)
  | readInit (tail context : Word)
  | takeItem (tail context acc : Word)
  | loadItem (tail context acc : Word)
  | loadAcc (tail context args : Word)
  | loadContext (tail args : Word)
  | restoreContext (tail args : Word)
  | readStep (tail context : Word)
  | clearContext (acc : Word)
  | giveResult

private def FoldData.scanning (C : FoldData) (p : BlockPhase) (unread seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 0)) (delimit unread ++ t) seen [] [] seen
  | .loadInit t a => C.frame (some (.inl 1)) t a [] [] unread (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 2)) t a seen [] [] (.output unread) .idle
  | .takeItem t a b => C.frame (some (.inl 4)) (delimit unread ++ t) a b seen []
  | .loadItem t a b => C.frame (some (.inl 5)) t a b unread [] .idle (.input seen)
  | .loadAcc t a args => C.frame (some (.inl 6)) t a unread [] [] .idle
      (.input (seen.flatMap (fun b => [true,b]) ++ args))
  | .loadContext t args => C.frame (some (.inl 7)) t unread [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inl 8)) t seen [] [] unread .idle (.input args)
  | .readStep t a => C.frame (some (.inl 9)) t a seen [] [] .idle (.output unread)
  | .clearContext acc => C.frame (some (.inl 10)) [] unread acc [] []
  | .giveResult => C.frame (some (.inl 11)) seen [] unread [] []

private def FoldData.afterBlock (C : FoldData) (p : BlockPhase) (seen : Word) : C.fTM.Cfg :=
  match p with
  | .saveContext t => C.frame (some (.inl 1)) t seen [] [] seen
  | .loadInit t a => C.frame (some (.inr (.inl C.tmI.main))) t a [] [] [] (.input seen) .idle
  | .readInit t a => C.frame (some (.inl 3)) t a seen [] []
  | .takeItem t a b => C.frame (some (.inl 5)) t a b seen []
  | .loadItem t a b => C.frame (some (.inl 6)) t a b [] [] .idle (.input (false::seen))
  | .loadAcc t a args => C.frame (some (.inl 7)) t a [] [] [] .idle
      (.input (true::false::(seen.flatMap (fun b => [true,b]) ++ args)))
  | .loadContext t args => C.frame (some (.inl 8)) t [] [] [] seen .idle
      (.input (seen.flatMap (fun b => [true,true,true,b]) ++ args))
  | .restoreContext t args => C.frame (some (.inr (.inr C.tmS.main))) t seen [] [] [] .idle (.input args)
  | .readStep t a => C.frame (some (.inl 3)) t a seen [] []
  | .clearContext acc => C.frame (some (.inl 11)) [] [] acc [] []
  | .giveResult => C.frame none seen [] [] [] []

private theorem FoldData.finishBlock (C : FoldData) (p : BlockPhase) (seen : Word) :
    C.fTM.step (C.scanning p [] seen) = some (C.afterBlock p seen) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moreBlock (C : FoldData) (p : BlockPhase) (b : Bool) (xs seen : Word) :
    C.fTM.step (C.scanning p (b::xs) seen) = some (C.scanning p xs (b::seen)) := by
  cases p <;>
    simp [FoldData.scanning,FoldData.frame, PortBlock.stacks,
      initList,haltList,FoldData.fTM,FoldData.fStmt,TM2.step,TM2.stepAux,delimit,
      FoldData.mkCfg,FoldData.initVar] <;>
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j)
  all_goals solve
    | (fin_cases j <;> rfl)
    | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmI.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
    | (by_cases h : j = C.tmS.k₁ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]) )
private theorem FoldData.moveBlock (C : FoldData) (p : BlockPhase) (xs : Word) :
    (flip bind C.fTM.step)^[xs.length+1] (some (C.scanning p xs [])) =
      some (C.afterBlock p xs.reverse) := by
  simpa only [List.append_nil] using reverseScan C.fTM.step (C.scanning p) (C.afterBlock p)
    (C.finishBlock p) (fun b ys acc => C.moreBlock p b ys acc) xs []
private theorem callBlock {M : FinTM2} {X : Type} {host : X → Option X}
    (embed : M.Cfg → X) (simulate : ∀ n a b,
      (flip bind M.step)^[n] (some a) = some b →
      (flip bind host)^[n] (some (embed a)) = some (embed b))
    {u v clock} (run : TM2OutputsInTime M u (some v) clock) {entry ret : X}
    (enter : entry = embed (initList M u)) (leave : embed (haltList M v) = ret) :
    (flip bind host)^[run.steps] (some entry) = some ret := by
  rw [enter,← leave]
  exact simulate _ _ _ run.evals_in_steps

private theorem joinBlock {X : Type} {f : X → Option X} {x y z : X} {n m : ℕ}
    (a : (flip bind f)^[n] (some x) = some y) (b : (flip bind f)^[m] (some y) = some z) :
    (flip bind f)^[m+n] (some x) = some z := by rw [Function.iterate_add_apply,a,b]

private theorem FoldData.callInit (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmI (u.map C.inI.invFun) (some (v.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.loadInit t a) u)) =
      some (C.scanning (.readInit t a) v []) := by
  let base := (C.afterBlock (.loadInit t a) u).stk
  refine callBlock (C.embedI (.inl 2) none C.tmS.initialState base)
    (fold_sim_tmI C C.fStmt (fun _ => rfl) none C.tmS.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private theorem FoldData.callStep (C : FoldData) (t a u v : Word) {clock}
    (run : TM2OutputsInTime C.tmS (u.map C.inS.invFun) (some (v.map C.outS.invFun)) clock) :
    (flip bind C.fTM.step)^[run.steps] (some (C.afterBlock (.restoreContext t u) a)) =
      some (C.scanning (.readStep t a) v []) := by
  let base := (C.afterBlock (.restoreContext t u) a).stk
  refine callBlock (C.embedS (.inl 9) none C.tmI.initialState base)
    (fold_sim_tmS C C.fStmt (fun _ => rfl) none C.tmI.initialState base) run ?_ ?_
  all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro k; rcases k with (j | j | j) <;> rfl

private def FoldData.loopCfg (C : FoldData) (a t b : Word) :=
  C.frame (some (.inl 3)) t a.reverse b.reverse [] []

private theorem FoldData.beginFold (C : FoldData) (a gs b : Word) {clock}
    (run : TM2OutputsInTime C.tmI (a.map C.inI.invFun) (some (b.map C.outI.invFun)) clock) :
    (flip bind C.fTM.step)^[b.length+1 + (run.steps + (a.reverse.length+1 + (a.length+1)))]
      (some (initList C.fTM (delimit a ++ gs))) = some (C.loopCfg a gs b) := by
  have h0 := C.moveBlock (.saveContext gs) a
  have h1 := C.moveBlock (.loadInit gs a.reverse) a.reverse
  have h2 := C.moveBlock (.readInit gs a.reverse) b
  have hi := C.callInit gs a.reverse a b run
  simp only [List.reverse_reverse] at h1
  have start : initList C.fTM (delimit a ++ gs) = C.scanning (.saveContext gs) a [] := by
    apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (i|i|i)
    · fin_cases i <;> rfl
    all_goals simp [initList,FoldData.fTM,FoldData.scanning,FoldData.frame,PortBlock.stacks]
  rw [start]
  apply joinBlock (b:=h2)
  apply joinBlock (b:=hi)
  apply joinBlock h0
  convert h1 using 3
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmI.k₀
  · subst j; simp [FoldData.scanning,FoldData.afterBlock,FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.afterBlock,FoldData.scanning,FoldData.frame,
    PortBlock.stacks,initList,h]

private theorem word_delimit (s tail : Word) :
    s.flatMap (fun b => [true,b]) ++ false :: tail = delimit s ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]

private theorem word_pair_delimit (s acc tail : Word) :
    s.flatMap (fun b => [true,true,true,b]) ++ true::false::(delimit acc ++ tail) =
      delimit (delimit s ++ acc) ++ tail := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [delimit,ih]
private theorem FoldData.idleStep (C : FoldData) (l : Option C.FΛ) (a b c d e : Word) :
    C.frame l a b c d e .idle (.input []) = C.frame l a b c d e := by
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (j|j|j) <;> try rfl
  by_cases h : j = C.tmS.k₀
  · subst j; simp [FoldData.frame,PortBlock.stacks,initList]
  · simp [FoldData.frame,PortBlock.stacks,initList,h]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : Word)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (run : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B')) (4*N+2*M+8+ps.eval (5*N+2*M+3))) := by
  have openBlock : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.scanning (.takeItem rem A.reverse B.reverse) G []) := by
    rw [Function.iterate_one,flip_bind_some]
    cases G <;> rfl
  let inp := delimit (delimit A ++ B) ++ G
  have take := C.moveBlock (.takeItem rem A.reverse B.reverse) G
  have item := C.moveBlock (.loadItem rem A.reverse B.reverse) G.reverse
  have acc := C.moveBlock (.loadAcc rem A.reverse (false::G)) B.reverse
  have ctx := C.moveBlock (.loadContext rem (true::false::(delimit B ++ G))) A.reverse
  have restore := C.moveBlock (.restoreContext rem inp) A
  have call := C.callStep rem A.reverse inp B' run
  have read := C.moveBlock (.readStep rem A.reverse) B'
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse,List.flatMap_nil,
    List.nil_append,word_delimit,word_pair_delimit,FoldData.idleStep] at take item acc ctx restore call read
  have chain := joinBlock (joinBlock (joinBlock (joinBlock (joinBlock (joinBlock
    (joinBlock openBlock take) item) acc) ctx) restore) call) read
  refine ⟨⟨⟨_,chain⟩,?_⟩⟩
  have size : inp.length ≤ 5*N+2*M+3 := by simp only [inp,List.length_append,length_delimit]; omega
  have bound := run.steps_le_m.trans (poly_eval_mono ps size)
  simp only [List.length_reverse]; omega

private theorem FoldData.endFold (C : FoldData) (a b : Word) :
    (flip bind C.fTM.step)^[b.reverse.length+1 + (a.reverse.length+1+1)]
      (some (C.loopCfg a [] b)) = some (haltList C.fTM b) := by
  have firstStep : (flip bind C.fTM.step)^[1] (some (C.loopCfg a [] b)) =
      some (C.scanning (.clearContext b.reverse) a.reverse []) := by rfl
  have clear := C.moveBlock (.clearContext b.reverse) a.reverse
  have copyOut := C.moveBlock .giveResult b.reverse
  simp only [FoldData.scanning,FoldData.afterBlock,List.reverse_reverse] at clear copyOut
  have chain := joinBlock (joinBlock firstStep clear) copyOut
  refine chain.trans (congrArg some ?_)
  apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  intro k; rcases k with (i|i|i)
  · fin_cases i <;> rfl
  all_goals simp [FoldData.frame,PortBlock.stacks,haltList,FoldData.fTM]
theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi, hMi⟩
  rcases hstep with ⟨Ms, hMs⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let B₀ := bitEncode (init a)
      have runI : TM2OutputsInTime C.tmI (A.map C.inI.invFun) (some (B₀.map C.outI.invFun))
          (Mi.time.eval A.length) := Mi.outputsFun a
      have initCost := runI.steps_le_m.trans (poly_eval_mono Mi.time hA_le)
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      let eInit : EvalsToInTime C.fTM.step (initList C.fTM (delimit A ++ GS))
          (some (C.loopCfg A GS B₀)) (2*N+M+3+Mi.time.eval N) :=
        ⟨⟨_, C.beginFold A GS B₀ runI⟩, by simp only [List.length_reverse]; omega⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N+M+3) := ⟨⟨_,C.endFold A B_fin⟩, by simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }, by intro k; rcases k with _ | ki | ks; exact inferInstance; exact hMi ki; exact hMs ks⟩
/-- Composition uses the fold controller's two component banks. After reading the
initializer's output it sends that word directly to the second component. -/
private def FoldData.pipeStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .inl 3 =>
    .pop (.inl 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (.inr (.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none,v.2)) (.goto (fun _ => .inl 3))))
        (.goto (fun _ => .inr (.inr C.tmS.main))))
  | .inl 9 => .halt
  | l => C.fStmt l

private abbrev FoldData.pipeTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := .inr (.inl C.tmI.k₀)
  k₁ := .inr (.inr C.tmS.k₁)
  Γ := C.fΓ
  Λ := C.FΛ
  main := .inr (.inl C.tmI.main)
  σ := C.Fσ
  initialState := C.initVar
  Γk₀Fin := C.tmI.Γk₀Fin
  m := C.pipeStmt

private def FoldData.loading (C : FoldData) (xs seen : Word) :=
  C.frame (some (.inl 3)) [] [] xs [] [] .idle (.input seen)

private theorem FoldData.pipeCopy (C : FoldData) (w : Word) :
    (flip bind C.pipeTM.step)^[w.reverse.length+1 + (w.length+1)]
      (some (C.scanning (.readInit [] []) w [])) = some (C.afterBlock (.restoreContext [] w) []) := by
  have read := reverseScan C.pipeTM.step (C.scanning (.readInit [] [])) (C.afterBlock (.readInit [] []))
    (C.finishBlock (.readInit [] [])) (C.moreBlock (.readInit [] [])) w []
  have send := reverseScan C.pipeTM.step C.loading (fun bits => C.afterBlock (.restoreContext [] bits) [])
    (by
      intro seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.afterBlock,FoldData.frame, PortBlock.stacks,
        initList,FoldData.pipeStmt,TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j) <;> rfl)
    (by
      intro b xs seen
      change TM2.step C.pipeStmt _ = _
      simp [FoldData.loading,FoldData.frame,PortBlock.stacks,initList,FoldData.pipeStmt,
        TM2.step,TM2.stepAux,FoldData.mkCfg,FoldData.initVar]
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro k; rcases k with (j|j|j)
      · fin_cases j <;> rfl
      · rfl
      · by_cases h : j = C.tmS.k₀ <;> (first | subst j; simp [Function.update] | simp [Function.update,h]))
    w.reverse []
  simp only [FoldData.afterBlock,FoldData.scanning,FoldData.loading,List.reverse_reverse,List.append_nil,
    FoldData.idleStep] at read send ⊢
  exact joinBlock read send

theorem isPolyTime_comp {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }, ?_⟩
  swap
  · intro k; rcases k with _ | ki | ks
    · exact inferInstance
    · exact hF ki
    · exact hG ks
  let u := bitEncode x
  let w := bitEncode (f x)
  let v := bitEncode (g (f x))
  let rf := F.outputsFun x
  let rg := G.outputsFun (f x)
  have outSize := evals_stk_length_le F.tm rf.steps _ _ rf.evals_in_steps F.tm.k₁
  rw [haltList_stk_k1,List.length_map] at outSize
  have inputSize := initList_stk_length_le F.tm (u.map F.inputAlphabet.invFun) F.tm.k₁
  rw [List.length_map] at inputSize
  have limF := rf.steps_le_m
  have size : w.length ≤ P.eval u.length := by
    have h := Nat.mul_le_mul_right (maxPushes F.tm) limF
    simp only [P,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    change w.length ≤ _ at outSize
    change rf.steps * maxPushes F.tm ≤ F.time.eval u.length * maxPushes F.tm at h
    exact outSize.trans (Nat.add_le_add inputSize h)
  have limG := rg.steps_le_m.trans (poly_eval_mono G.time size)
  let blank : ∀ k : C.FK, List (C.fΓ k) := fun _ => []
  have firstRun : (flip bind C.pipeTM.step)^[rf.steps] (some (initList C.pipeTM (u.map C.inI.invFun))) =
      some (C.scanning (.readInit [] []) w []) := by
    refine callBlock (C.embedI (.inl 2) none C.tmS.initialState blank)
      (fold_sim_tmI C C.pipeStmt (fun _ => rfl) none C.tmS.initialState blank) rf ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j)
    all_goals solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmI.k₀ <;> (first | subst j; simp [FoldData.pipeTM,initList,FoldData.embedI,blank,C,u] | simp [FoldData.pipeTM,initList,FoldData.embedI,blank,h]))
      | (simp [FoldData.pipeTM,initList,FoldData.embedI,blank]; split <;> rfl)
  have secondRun :
      (flip bind C.pipeTM.step)^[rg.steps] (some (C.afterBlock (.restoreContext [] w) [])) =
        some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) := by
    refine callBlock (C.embedS (.inl 9) none C.tmI.initialState blank)
      (fold_sim_tmS C C.pipeStmt (fun _ => rfl) none C.tmI.initialState blank) rg ?_ ?_
    all_goals apply Option.some.inj; refine stackAgreement ?_ ?_ ?_ <;> try rfl
    all_goals intro k; rcases k with (j|j|j) <;> first | rfl | (fin_cases j <;> rfl)
  have halt : (flip bind C.pipeTM.step)^[1] (some (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v))) =
      some (haltList C.pipeTM (v.map C.outS.invFun)) := by
    rw [Function.iterate_one]
    change TM2.step C.pipeStmt (C.frame (some (.inl 9)) [] [] [] [] [] .idle (.output v)) = _
    change some (C.frame none [] [] [] [] [] .idle (.output v)) = _
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro k; rcases k with (j|j|j) <;> solve
      | rfl
      | (fin_cases j <;> rfl)
      | (by_cases h : j = C.tmS.k₁ <;> simp [FoldData.frame,FoldData.pipeTM,haltList,PortBlock.stacks,h])
  have total := joinBlock (joinBlock (joinBlock firstRun (C.pipeCopy w)) secondRun) halt
  refine ⟨⟨_,total⟩,?_⟩
  change rf.steps ≤ F.time.eval u.length at limF
  change rg.steps ≤ G.time.eval (P.eval u.length) at limG
  change _ ≤ (F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P).eval u.length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,List.length_reverse]
  omega
end PolyTimeLib
namespace PolyTimeRatLib
open ComplexityTheory BitstringEncoding Turing Computability
theorem isPolyTime_of_bitEncode_eq_cod {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : α → γ} (hg : IsPolyTime g)
    (h : ∀ a, bitEncode (f a) = bitEncode (g a)) : IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun a
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [h a]
  exact hout
end PolyTimeRatLib
namespace PolyTimeLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
/-- The raw accumulator of the one-element contextual fold has the identity encoding. -/
private structure RawWord where
  bits : List Bool

local instance : BitstringEncoding RawWord where
  encode := RawWord.bits
  decode := fun bs => some ⟨bs⟩
  decode_encode := fun _ => rfl

private lemma outputSize {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    ∃ P : Polynomial ℕ, ∀ x, (bitEncode (f x)).length ≤ P.eval (bitEncode x).length := by
  obtain ⟨M⟩ := hf
  refine ⟨Polynomial.X + M.time * Polynomial.C (maxPushes M.tm), fun x => ?_⟩
  let run := M.outputsFun x
  have h := evals_stk_length_le M.tm run.steps _ _ run.evals_in_steps M.tm.k₁
  rw [haltList_stk_k1, List.length_map] at h
  have h₀ := initList_stk_length_le M.tm ((bitEncode x).map M.inputAlphabet.invFun) M.tm.k₁
  rw [List.length_map] at h₀
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_right _ run.steps_le_m))

/-- Use one iteration to concatenate the self-delimited context and the encoded result.
For arbitrary loop inputs each additional iteration prepends exactly one context block. -/
theorem isPolyTime_pairId {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) : IsPolyTime (fun x => (x, f x)) := by
  let init (x : α) : RawWord := ⟨bitEncode (f x)⟩
  let step (s : (α × RawWord) × Bool) : RawWord := ⟨bitEncode s.1⟩
  have hi : IsPolyTime init := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod hf (fun _ => rfl)
  have hs : IsPolyTime step := PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod
    (isPolyTime_fst (α:=α × RawWord) (β:=Bool)) (fun _ => rfl)
  obtain ⟨P,hP⟩ := outputSize hf
  have cost := isPolyTime_foldlCtx hi hs (P + Polynomial.X * Polynomial.X) (by
    intro x done rem
    have size (xs : List Bool) (v : RawWord) :
        (xs.foldl (fun b g => step ((x,b),g)) v).bits.length =
          v.bits.length + xs.length * (delimit (bitEncode x)).length := by
      induction xs generalizing v with
      | nil => simp
      | cons a xs ih =>
        rw [List.foldl_cons, ih]
        simp only [step,bitEncode_pair,List.length_append,List.length_cons,Nat.succ_mul]
        change _ + v.bits.length + _ = _
        omega
    let N := (bitEncode (x,done ++ rem)).length
    have hd : (delimit (bitEncode x)).length ≤ N := by simp [N,bitEncode_pair]
    have hx : (bitEncode x).length ≤ N := by rw [length_delimit] at hd; omega
    have hn := list_length_le_bitEncode_length (done ++ rem)
    have hn' : done.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append] at *
      omega
    change (done.foldl _ (init x)).bits.length ≤ _
    rw [size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
    exact Nat.add_le_add ((hP x).trans (poly_eval_mono P hx)) (Nat.mul_le_mul hn' hd))
  have tagged : IsPolyTime (fun x : α => (x,[false])) :=
    delimitedOutput true (fun x => (x,[false])) (fun _ => rfl)
  exact PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod (isPolyTime_comp tagged cost) (fun _ => rfl)
theorem isPolyTime_pair {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := isPolyTime_comp isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := isPolyTime_comp hp1 hp2
  exact isPolyTime_comp hp12 isPolyTime_dropFirst
/-- Apply a binary machine to two independently computed values. -/
theorem combineP {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
    [BitstringEncoding C] [BitstringEncoding D] {f : A → B} {g : A → C} {op : B × C → D}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hop : IsPolyTime op) :
    IsPolyTime (fun a => op (f a,g a)) := isPolyTime_comp (isPolyTime_pair hf hg) hop

/-- A true input bit emits a one-element list. A false bit emits the empty list. -/
private abbrev flagTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ := .pop () (fun _ b => b.getD false) (.branch id
    (.load (fun _ => false) (.push () (fun _ => false) (.push () (fun _ => false)
      (.push () (fun _ => true) .halt)))) .halt)

private theorem flagP : IsPolyTime (fun b : Bool => if b then [false] else []) := by
  refine ⟨{ tm := flagTM, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }, fun _ => inferInstance⟩
  cases b <;> rfl

/-- With zero flags the accumulator is the second input. Every flag replaces it
with the first input. Thus one bounded contextual fold selects between them. -/
theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  let step (p : ((β × β) × β) × Bool) := p.1.1.1
  have hs : IsPolyTime step := isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have fold := isPolyTime_foldlCtx (init:=@Prod.snd β β) isPolyTime_snd hs Polynomial.X (by
    intro x done rem
    obtain ⟨u,v⟩ := x
    have mem (xs : List Bool) (v : β) :
        xs.foldl (fun b g => step (((u,v),b),g)) v = v ∨
        xs.foldl (fun b g => step (((u,v),b),g)) v = u := by
      cases xs with
      | nil => exact Or.inl rfl
      | cons a t =>
        right
        change t.foldl (fun _ _ => u) u = u
        induction t with
        | nil => rfl
        | cons a t ih => exact ih
    rcases mem done v with h | h <;> rw [h] <;>
      simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit] <;> omega)
  have run := combineP (isPolyTime_snd (α:=Bool) (β:=β × β))
    (isPolyTime_comp isPolyTime_fst flagP) fold
  convert run using 1
  funext ⟨b,u,v⟩
  cases b <;> rfl
theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  combineP hc (isPolyTime_pair ht he) isPolyTime_select
private theorem consP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  PolyTimeRatLib.isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

private theorem reverseOntoP {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.2.reverse ++ p.1) := by
  let step (p : (List α × List α) × α) := p.2 :: p.1.2
  have hs : IsPolyTime step := combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) consP
  have act (xs acc : List α) : xs.foldl (fun v a => a :: v) acc = xs.reverse ++ acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons a l ih => simp [ih, List.append_assoc]
  have rev (xs : List α) : (bitEncode xs.reverse).length = (bitEncode xs).length := by
    induction xs with
    | nil => rfl
    | cons a l ih =>
      simp only [List.reverse_cons,bitEncode_append,bitEncode_cons,bitEncode_nil,List.length_nil,List.length_append,ih]
      omega
  have fold := isPolyTime_foldlCtx (init:=id (α:=List α)) isPolyTime_id hs Polynomial.X (by
    intro x done rem
    change (bitEncode (done.foldl (fun v a => a :: v) x)).length ≤ _
    rw [act]
    simp only [bitEncode_append,List.length_append,rev,Polynomial.eval_X,bitEncode_pair,length_delimit]
    omega)
  simpa only [step,act,id_eq] using fold

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  have rev := combineP (isPolyTime_const ([] : List α))
    (isPolyTime_fst (α:=List α) (β:=List α)) reverseOntoP
  simpa only [List.append_nil,List.reverse_reverse] using
    combineP isPolyTime_snd rev reverseOntoP
private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]
/-- Concatenate a polynomial-size output for each item, retaining a shared context. -/
private theorem collectWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → List γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.flatMap (fun b => f (z.1,b))) := by
  obtain ⟨P,hP⟩ := outputSize hf
  have step : IsPolyTime (fun z : (α × List γ) × β => z.1.2 ++ f (z.1.1,z.2)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd hf) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List γ)) step (Polynomial.X * P) (by
    intro a used rest
    change (bitEncode (used.foldl (fun acc b => acc ++ f (a,b)) [])).length ≤ _
    rw [foldl_append_flatMap (fun b => f (a,b)),List.nil_append]
    let N := (bitEncode (a,used++rest)).length
    have sub (b) (hb : b ∈ used) : (bitEncode (a,b)).length ≤ N := by
      have h := elem_bitEncode_le_list_bitEncode (List.mem_append_left rest hb)
      simp only [N,bitEncode_pair,List.length_append]
      omega
    have bound (xs : List β) (inside : ∀ b ∈ xs, b ∈ used) :
        (bitEncode (xs.flatMap (fun b => f (a,b)))).length ≤ xs.length * P.eval N := by
      induction xs with
      | nil => simp [bitEncode_nil]
      | cons b xs ih =>
        have one := (hP (a,b)).trans (poly_eval_mono P (sub b (inside b List.mem_cons_self)))
        have tail := ih (fun c hc => inside c (List.mem_cons_of_mem _ hc))
        simpa only [List.flatMap_cons,bitEncode_append,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one tail
    have len := list_length_le_bitEncode_length (used++rest)
    have small : used.length ≤ N := by
      simp only [N,bitEncode_pair,List.length_append]
      rw [List.length_append] at len
      omega
    simpa only [Polynomial.eval_mul,Polynomial.eval_X] using
      (bound used (fun _ h => h)).trans (Nat.mul_le_mul_right _ small))
  change IsPolyTime (fun z : α × List β => z.2.foldl (fun acc b => acc ++ f (z.1,b)) []) at fold
  simpa only [foldl_append_flatMap,List.nil_append] using fold

private theorem mapWithContext {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α × β → γ} (hf : IsPolyTime f) :
    IsPolyTime (fun z : α × List β => z.2.map (fun b => f (z.1,b))) := by
  have singleton (a : α) (l : List β) : l.flatMap (fun b => [f (a,b)]) = l.map (fun b => f (a,b)) := by
    induction l with
    | nil => rfl
    | cons b bs ih => simp [ih]
  simpa only [singleton] using collectWithContext (isPolyTime_comp hf isPolyTime_singleton)

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) : IsPolyTime (fun xs : List α => xs.map g) :=
  isPolyTime_comp (f:=fun xs : List α => (false,xs)) (g:=fun z : Bool × List α => z.2.map g)
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) (mapWithContext (isPolyTime_comp (isPolyTime_snd (α:=Bool)) hg))

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs
private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl
lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h
lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl
private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega
lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm
private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)
private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega
private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h
private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]
private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])
lemma encodeNat_zero : encodeNat 0 = [] := rfl
private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm
lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega
lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega
lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega
private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring
private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]
private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys
private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)
private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)
private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  apply reverseScan addNatTM.step (fun xs acc => mkAddCfg (some 0) false (delimit xs ++ rest) acc []) (fun acc => mkAddCfg (some 1) false rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 1) false s0 zs acc) (fun acc => mkAddCfg (some 2) false s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]
private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  apply reverseScan addNatTM.step (fun zs acc => mkAddCfg (some 3) false acc zs []) (fun acc => mkAddCfg none false acc [] [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega
theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)
private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩
private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, flip_bind_some]
    refine stackAgreement ?_ ?_ ?_ <;> try rfl
    intro i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      refine stackAgreement ?_ ?_ ?_ <;> try rfl
      intro i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply, flip_bind_some, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl
private theorem readBitsP {α : Type} [BitstringEncoding α] : IsPolyTime (fun x : α => (bitEncode x).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }, fun _ => inferInstance⟩
  let X := bitEncode n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega
theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := readBitsP
private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0
private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]
private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega
private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)
theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    combineP hAcc2 hAddA isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := isPolyTime_comp (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    isPolyTime_pair isPolyTime_fst hMSB2
  have hComp := isPolyTime_comp hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp
private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys
private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits,ofBitsLE]
    | cons y ys ih =>
      cases y <;> simp only [leBits,Bool.false_beq,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,ih.1,ih.2,ofBitsLE,Bool.toNat_false,Bool.toNat_true] <;>
        constructor <;> apply decide_eq_decide.mpr <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      cases x <;> simp [leBits, (ih []).1, (ih []).2, ofBitsLE]
    | cons y ys =>
      cases x <;> cases y <;> simp [leBits, (ih ys).1, (ih ys).2, ofBitsLE] <;> omega
private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))
private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩
private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  apply reverseScan leNatTM.step (fun xs acc => mkLeCfg (some 0) true (delimit xs ++ rest) acc []) (fun acc => mkLeCfg (some 1) true rest acc [])
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  apply reverseScan leNatTM.step (fun zs acc => mkLeCfg (some 1) true s0 zs acc) (fun acc => mkLeCfg (some 2) true s0 [] acc)
  all_goals intros; refine stackAgreement ?_ ?_ ?_ <;> try rfl
  all_goals intro i; fin_cases i <;> rfl
private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, flip_bind_some]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        flip_bind_some, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        flip_bind_some, hstep, ihx, leBits]
theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }, fun _ => inferInstance⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega
private lemma sumWordBound (xs : List ℕ) : xs.sum < 2^(bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    have digit := ofBitsLE_lt_two_pow (encodeNat a)
    rw [ofBitsLE_encodeNat] at digit
    let n := (bitEncode a).length
    let m := (bitEncode xs).length
    have hn : 2^n ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 2^m ≤ 2^(2*n+m) := Nat.pow_le_pow_right (by decide) (by omega)
    change a < 2^n at digit
    change xs.sum < 2^m at ih
    rw [List.sum_cons,bitEncode_cons,List.length_append,length_delimit]
    change a + xs.sum < 2 ^ (2*n+1+m)
    rw [show 2*n+1+m = (2*n+m)+1 by omega, pow_succ]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  have step := combineP (isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=ℕ)) isPolyTime_snd) isPolyTime_snd
    isPolyTime_addNat
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) (0:ℕ)) step Polynomial.X (by
    intro a used rest
    change (encodeNat (used.foldl (·+·) 0)).length ≤ _
    rw [← List.sum_eq_foldl]
    apply (encodeNat_length_le_of_lt_two_pow _ _ (sumWordBound used)).trans
    simp [bitEncode_pair,bitEncode_append]
    omega)
  simpa only [← List.sum_eq_foldl,id_eq] using
    combineP (isPolyTime_const false) (isPolyTime_id (α:=List ℕ)) fold
theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    isPolyTime_comp (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1
theorem isPolyTime_unaryBitLenSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => List.replicate ((bitEncode x).length + 1) true) := by
  have bits := isPolyTime_comp (readBitsP (α:=α)) (isPolyTime_map (isPolyTime_const (α:=Bool) true))
  simpa only [List.map_const',List.length_reverse,List.replicate_succ] using
    combineP (isPolyTime_const true) bits consP
private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]
theorem isPolyTime_pow2Len : IsPolyTime (fun us : List Bool => 2 ^ us.length) := by
  let upd (p : (Bool × ℕ) × Bool) := p.1.2 + p.1.2
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × ℕ) (β:=Bool)) isPolyTime_snd
  have hu : IsPolyTime upd := combineP acc acc isPolyTime_addNat
  have val (xs : List Bool) (n : ℕ) : xs.foldl (fun v _ => v+v) n = n * 2^xs.length := by
    induction xs generalizing n with
    | nil => simp
    | cons a t ih => simp [ih,pow_succ]; ring
  have fold := isPolyTime_foldlCtx (init:=fun _ : Bool => 1) (isPolyTime_const 1) hu
    (Polynomial.X + 1) (by
      intro x done rem
      change (bitEncode (done.foldl (fun v _ => v+v) 1)).length ≤ _
      rw [val,one_mul,bitEncode_nat_eq,encodeNat_two_pow]
      have h := list_length_le_bitEncode_length (done ++ rem)
      simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,bitEncode_pair] at *
      omega)
  simpa only [upd,val,one_mul,id_eq] using
    combineP (isPolyTime_const false) isPolyTime_id fold
def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k
private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega
private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith
theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    combineP (isPolyTime_comp
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_append
  have hStep := isPolyTime_pair hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    isPolyTime_pair (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp
end PolyTimeLib
namespace PolyTimeRatLib
open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open PolyTimeLib
theorem isPolyTime_of_bitEncode_eq_dom {α δ β : Type}
    [BitstringEncoding α] [BitstringEncoding δ] [BitstringEncoding β]
    {f : α → β} {g : δ → β} {enc : α → δ} (hg : IsPolyTime g)
    (he : ∀ a, bitEncode (enc a) = bitEncode a) (hf : ∀ a, f a = g (enc a)) :
    IsPolyTime f := by
  rcases hg with ⟨M, hM⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }, hM⟩
  have hout := M.outputsFun (enc a)
  change TM2OutputsInTime M.tm ((bitEncode a).map M.inputAlphabet.invFun)
    (some ((bitEncode (f a)).map M.outputAlphabet.invFun)) (M.time.eval (bitEncode a).length)
  rw [← he a, hf a]
  exact hout
theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.mapWithContext hg)

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) :=
  isPolyTime_comp (f:=fun x => (x,f x)) (isPolyTime_pair isPolyTime_id hf) (PolyTimeLib.collectWithContext hh)

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1
theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1
theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    combineP isPolyTime_leNat
        (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat)
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1
lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega
/-- Read a bounded natural answer one binary digit at a time. Only queries at
positive candidates have to agree with the cutoff; this includes truncation at zero. -/
private theorem cutoffNatP (value : ℕ × ℕ → ℕ) (small : ∀ a, value a ≤ a.1)
    (test : (ℕ × ℕ) × ℕ → Bool) (ht : IsPolyTime test)
    (cut : ∀ a q, 0 < q → (test (a,q) = true ↔ q ≤ value a)) : IsPolyTime value := by
  let advance (a : ℕ × ℕ) (r p : ℕ) := if test (a,r+p) then r+p else r
  have bounded (a) (xs : List ℕ) (r) (hr : r ≤ value a) : xs.foldl (advance a) r ≤ value a := by
    induction xs generalizing r with
    | nil => exact hr
    | cons p xs ih =>
      apply ih
      dsimp only [advance]
      split
      · rename_i ok
        by_cases pos : 0 < r+p
        · exact (cut a _ pos).mp ok
        · omega
      · exact hr
  have digits (a) (k r) (lo : r ≤ value a) (hi : value a < r+2^k) :
      (revPows k).foldl (advance a) r = value a := by
    induction k generalizing r with
    | zero => simp only [pow_zero] at hi; change r = value a; omega
    | succ k ih =>
      rw [revPows,List.foldl_cons]
      have pos : 0 < r+2^k := by positivity
      have testEq := cut a _ pos
      rw [Nat.pow_succ] at hi
      dsimp only [advance]
      split
      · rename_i h
        have lower := testEq.mp h
        apply ih <;> omega
      · rename_i h
        have upper := mt testEq.mpr h
        apply ih <;> omega
  have cand : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.2+z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have step : IsPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) cand ht)
      cand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have fold := isPolyTime_foldlCtx (init:=fun _ : ℕ × ℕ => 0) (isPolyTime_const 0) step Polynomial.X (by
    intro a used rest
    have bound := bounded a used 0 (Nat.zero_le _)
    have len := encodeNat_length_mono (bound.trans (small a))
    change (encodeNat (used.foldl (advance a) 0)).length ≤ _
    obtain ⟨x,y⟩ := a
    change _ ≤ (encodeNat x).length at len
    simp only [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_nat_eq]
    omega)
  have pows := isPolyTime_comp (isPolyTime_fst (α:=ℕ) (β:=ℕ)) isPolyTime_powersDesc
  have computed := combineP isPolyTime_id pows fold
  convert computed using 1
  funext a
  have hi := ofBitsLE_lt_two_pow (encodeNat a.1)
  rw [ofBitsLE_encodeNat] at hi
  exact (digits a _ 0 (Nat.zero_le _) (by simpa using (small a).trans_lt hi)).symm

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  apply cutoffNatP _ (fun a => Nat.sub_le ..) (fun z => decide (z.1.2+z.2 ≤ z.1.1))
  · exact combineP (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat
  · intro a q pos
    simp only [decide_eq_true_eq]
    omega

theorem isPolyTime_divNat : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := by
  apply cutoffNatP _ (fun a => Nat.div_le_self ..)
    (fun z => decide (0 < z.1.2) && decide (z.2*z.1.2 ≤ z.1.1))
  · have divisor : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have nonzero := combineP (isPolyTime_const 1) divisor isPolyTime_leNat
    exact combineP nonzero (combineP (combineP isPolyTime_snd divisor isPolyTime_mulNat)
      (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat) isPolyTime_and
  · intro a q pos
    by_cases h : 0 < a.2
    · simp [h,Nat.le_div_iff_mul_le h]
    · have hz : a.2 = 0 := by omega
      simp [hz,pos.ne']

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := by
  simpa only [Nat.mod_eq_sub_mul_div] using
    (combineP (isPolyTime_fst (α:=ℕ) (β:=ℕ))
      (combineP isPolyTime_snd isPolyTime_divNat isPolyTime_mulNat) isPolyTime_subNat)

private def euclidStep (xy : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if decide (xy.2 = 0) then xy else (xy.2, xy.1 % xy.2)
private lemma euclidStep_zero (x : ℕ) (c : Bool) : euclidStep (x, 0) c = (x, 0) := rfl
private lemma euclidStep_pos {x y : ℕ} (hy : y ≠ 0) (c : Bool) :
    euclidStep (x, y) c = (y, x % y) := by
  simp [euclidStep, hy]
private lemma foldl_euclidStep_inv (a b : ℕ) (xs : List Bool) (x y : ℕ)
    (hgcd : Nat.gcd x y = Nat.gcd a b) (hmax : x ≤ max a b ∧ y ≤ max a b) :
    let res := xs.foldl euclidStep (x, y)
    Nat.gcd res.1 res.2 = Nat.gcd a b ∧ res.1 ≤ max a b ∧ res.2 ≤ max a b := by
  induction xs generalizing x y with
  | nil => exact ⟨hgcd, hmax⟩
  | cons c xs ih =>
    simp only [List.foldl_cons]
    by_cases hy : y = 0
    · subst hy
      rw [euclidStep_zero]
      exact ih x 0 hgcd hmax
    · rw [euclidStep_pos hy]
      apply ih
      · rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec, Nat.gcd_comm]
        exact hgcd
      · exact ⟨hmax.2, le_trans (Nat.mod_le x y) hmax.1⟩
/-- After two Euclidean steps, the second coordinate is at most half its previous value. -/
private lemma euclid_halves (x y : ℕ) (c d : Bool) :
    2 * (euclidStep (euclidStep (x,y) c) d).2 ≤ y := by
  rcases Nat.eq_zero_or_pos y with rfl | pos
  · simp only [euclidStep_zero, Nat.mul_zero, le_refl]
  rw [euclidStep_pos pos.ne']
  by_cases h : x % y = 0
  · simp [h,euclidStep_zero]
  rw [euclidStep_pos h]
  have rlt := Nat.mod_lt x pos
  have small := Nat.mod_lt y (Nat.pos_of_ne_zero h)
  have q := Nat.div_add_mod y (x%y)
  have one : 1 ≤ y / (x%y) := Nat.div_pos rlt.le (Nat.pos_of_ne_zero h)
  have room := Nat.mul_le_mul_left (x%y) one
  change 2 * (y % (x % y)) ≤ y
  omega

private lemma euclid_terminal (xs : List Bool) (x y k : ℕ) (val : y < 2^k)
    (fuel : 2*k ≤ xs.length) : (xs.foldl euclidStep (x,y)).2 = 0 := by
  induction k generalizing xs x y with
  | zero =>
    have : y = 0 := by simpa using val
    subst y
    induction xs with
    | nil => rfl
    | cons c l ih => simpa only [List.foldl_cons,euclidStep_zero] using ih (by omega)
  | succ k ih =>
    rcases xs with _ | ⟨c,_ | ⟨d,xs⟩⟩
    · simp at fuel
    · simp only [List.length_cons,List.length_nil] at fuel; omega
    have half := euclid_halves x y c d
    rw [Nat.pow_succ] at val
    rw [List.foldl_cons,List.foldl_cons]
    let z := euclidStep (euclidStep (x,y) c) d
    have shrunk : z.2 < 2^k := by change (euclidStep (euclidStep (x,y) c) d).2 < 2^k; omega
    exact ih xs z.1 z.2 shrunk (by simp only [List.length_cons] at fuel; omega)

theorem isPolyTime_gcdNat : IsPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) := by
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => decide (q.1.2.2 = 0)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hXY : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hNext : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool =>
      (q.1.2.2, q.1.2.1 % q.1.2.2)) :=
    isPolyTime_pair
      (isPolyTime_comp hXY isPolyTime_snd)
      (isPolyTime_comp hXY isPolyTime_modNat)
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool => euclidStep q.1.2 q.2) :=
    isPolyTime_ite hCond hXY hNext
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List Bool => p.2.foldl euclidStep p.1) := by
    refine isPolyTime_foldlCtx isPolyTime_id hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => euclidStep b g) (id ab) = done.foldl euclidStep ab := rfl
    rw [hfold_eq]
    have hinv := foldl_euclidStep_inv ab.1 ab.2 done ab.1 ab.2 rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hlen_max : (encodeNat (max ab.1 ab.2)).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, bitEncode_nat_eq, List.length_append, length_delimit]
      rcases max_choice ab.1 ab.2 with hmax | hmax <;> rw [hmax] <;> omega
    have hlen_ab : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have h1 : (encodeNat (done.foldl euclidStep ab).1).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.1) (le_trans hlen_max hlen_ab)
    have h2 : (encodeNat (done.foldl euclidStep ab).2).length ≤ N :=
      le_trans (encodeNat_length_mono hinv.2.2) (le_trans hlen_max hlen_ab)
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  let uFn : (ℕ × ℕ) → List Bool := fun ab => List.replicate ((bitEncode ab).length + 1) true
  have huFn : IsPolyTime uFn := isPolyTime_unaryBitLenSucc
  have hLenList : IsPolyTime (fun ab : ℕ × ℕ => uFn ab ++ uFn ab) :=
    isPolyTime_comp (f := fun ab : ℕ × ℕ => (uFn ab, uFn ab)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (isPolyTime_pair huFn huFn) isPolyTime_append
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, uFn ab ++ uFn ab)) :=
    isPolyTime_pair isPolyTime_id hLenList
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_fst
  have heq : (fun ab : ℕ × ℕ => ((uFn ab ++ uFn ab).foldl euclidStep ab).1) =
      (fun ab : ℕ × ℕ => Nat.gcd ab.1 ab.2) := by
    funext ⟨a, b⟩
    set xs := uFn (a, b) ++ uFn (a, b)
    have hinv := foldl_euclidStep_inv a b xs a b rfl ⟨le_max_left _ _, le_max_right _ _⟩
    have hzero : (xs.foldl euclidStep (a, b)).2 = 0 := by
      apply euclid_terminal xs a b (encodeNat b).length
      · simpa only [ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat b)
      · simp only [xs,uFn,List.length_append,List.length_replicate,bitEncode_pair,
          length_delimit,bitEncode_nat_eq]
        omega
    rw [← hinv.1, hzero, Nat.gcd_zero_right]
  exact heq ▸ hComp

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith
theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  let addIndex (acc : List ℕ) (_ : α) := acc ++ [acc.length]
  have indices (xs : List α) (k : ℕ) :
      xs.foldl addIndex (List.range k) = List.range (k + xs.length) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, addIndex, List.length_range, ← List.range_succ,
        ih, List.length_cons]
      congr 1
      omega
  have acc := isPolyTime_comp (isPolyTime_fst (α:=Bool × List ℕ) (β:=α)) isPolyTime_snd
  have step := combineP acc
    (isPolyTime_comp (isPolyTime_comp acc isPolyTime_listLength) isPolyTime_singleton) isPolyTime_append
  have fold := isPolyTime_foldlCtx (isPolyTime_const (α:=Bool) ([] : List ℕ)) step
    (Polynomial.X * (2 * Polynomial.X + 1)) (by
      intro a done rem
      change (bitEncode (done.foldl addIndex (List.range 0))).length ≤ _
      rw [indices,zero_add]
      let N := (bitEncode (a,done ++ rem)).length
      have len := list_length_le_bitEncode_length (done ++ rem)
      have bound : done.length ≤ N := by
        simp only [N,bitEncode_pair,List.length_append] at *
        omega
      exact (bitEncode_range_len _ _ bound).trans (by
        simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one] using Nat.mul_le_mul_right (2*N+1) bound))
  have run := combineP (isPolyTime_const false) (isPolyTime_id (α:=List α)) fold
  change IsPolyTime (fun xs : List α => xs.foldl addIndex (List.range 0)) at run
  simpa only [indices,zero_add] using run
private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']
private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)
theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    isPolyTime_comp
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := isPolyTime_pair hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    isPolyTime_pair isPolyTime_snd isPolyTime_fst
  have hComp := isPolyTime_comp (isPolyTime_comp hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

theorem isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) :=
    isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst isPolyTime_leNat) isPolyTime_not
  have heq : (fun p : ℕ × ℕ => !decide (p.2 ≤ p.1)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩
    by_cases h : a < b
    · have h' : ¬ b ≤ a := by omega
      simp [h, h']
    · have h' : b ≤ a := by omega
      simp [h, h']
  exact heq ▸ h1


theorem isPolyTime_listRangeSucc {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range (xs.length + 1)) := by
  have h1 : IsPolyTime (fun xs : List α => List.range xs.length ++ [xs.length]) :=
    combineP isPolyTime_listIndices
      (isPolyTime_comp isPolyTime_listLength isPolyTime_singleton) isPolyTime_append
  have heq : (fun xs : List α => List.range xs.length ++ [xs.length]) =
      (fun xs : List α => List.range (xs.length + 1)) := by
    funext xs
    exact (List.range_succ).symm
  exact heq ▸ h1

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  simp [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega
end PolyTimeRatLib
end

end OMA.TwoHalfH2.PT

/-! ## Part 3: Bridge from `IsPolyTime` to `PolyTimeBool` + Extra Combinators -/

namespace OMA.TwoHalfH2.PolyBridge

open Computability Turing StateTransition OMA.TwoHalfH2.PT
open OMA.TwoHalfH2.PT.BitstringEncoding
open OMA.TwoHalfH2.PT.ComplexityTheory
open OMA.TwoHalfH2.PT.PolyTimeLib
open OMA.TwoHalfH2.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

private abbrev rawToListBoolTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto (fun _ => 1))))))
          .halt)

private abbrev mkRawCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : rawToListBoolTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma rawToListBool_phase0 (xs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[xs.length + 1] (some (mkRawCfg (some 0) xs acc)) =
      some (mkRawCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc) =
        some (mkRawCfg (some 0) xs (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[xs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma rawToListBool_phase1 (zs acc : List Bool) :
    (flip bind rawToListBoolTM.step)^[zs.length + 1] (some (mkRawCfg (some 1) acc zs)) =
      some (mkRawCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change rawToListBoolTM.step (mkRawCfg (some 1) acc []) = some (mkRawCfg none (bitEncode ([] : List Bool) ++ acc) [])
    simp only [bitEncode_nil, List.nil_append]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs)) =
        some (mkRawCfg (some 1) (true :: b :: false :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind rawToListBoolTM.step)^[zs.length + 1] (rawToListBoolTM.step (mkRawCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc)]
    have hbe : bitEncode (b :: zs).reverse ++ acc = bitEncode zs.reverse ++ (true :: b :: false :: acc) := by
      rw [List.reverse_cons, bitEncode_append, List.append_assoc]
      rfl
    rw [hbe]

private theorem isPolyTime_rawToListBool : IsPolyTime (fun x : RawBits => x.val) := by
  refine ⟨{
    tm := rawToListBoolTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }, fun _ => inferInstance⟩
  let s : List Bool := x.val
  change TM2OutputsInTime rawToListBoolTM (List.map (Equiv.refl Bool).invFun s)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode s)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval s.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList rawToListBoolTM s = mkRawCfg (some 0) s [] := rfl
  have hhalt : mkRawCfg none (bitEncode s) [] = haltList rawToListBoolTM (bitEncode s) := rfl
  have hp0 := rawToListBool_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := rawToListBool_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo rawToListBoolTM.step (initList rawToListBoolTM s) (some (mkRawCfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo rawToListBoolTM.step (mkRawCfg (some 1) [] s.reverse) (some (haltList rawToListBoolTM (bitEncode s))) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans rawToListBoolTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev listBoolToRawTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.pop 0 (fun _ _ => none)
                (.goto (fun _ => 0)))))
          (.goto (fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkRaw2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : listBoolToRawTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma listBoolToRaw_phase0 (xs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[xs.length + 1] (some (mkRaw2Cfg (some 0) (bitEncode xs) acc)) =
      some (mkRaw2Cfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_nil]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b xs ih =>
    have hbe : bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := by
      rw [bitEncode_cons]; rfl
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc) =
        some (mkRaw2Cfg (some 0) (bitEncode xs) (b :: acc)) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 0) none _ = TM2.Cfg.mk (some 0) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [hbe, List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[xs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 0) (true :: b :: false :: bitEncode xs) acc)) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma listBoolToRaw_phase1 (zs acc : List Bool) :
    (flip bind listBoolToRawTM.step)^[zs.length + 1] (some (mkRaw2Cfg (some 1) acc zs)) =
      some (mkRaw2Cfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change some _ = some _
    congr 1
    change TM2.Cfg.mk none none _ = TM2.Cfg.mk none none _
    congr 1; funext i; fin_cases i <;> rfl
  | cons b zs ih =>
    have hstep : listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs)) =
        some (mkRaw2Cfg (some 1) (b :: acc) zs) := by
      change some _ = some _
      congr 1
      change TM2.Cfg.mk (some 1) none _ = TM2.Cfg.mk (some 1) none _
      congr 1; funext i; fin_cases i <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind listBoolToRawTM.step)^[zs.length + 1]
      (listBoolToRawTM.step (mkRaw2Cfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc)]
    simp [List.reverse_cons, List.append_assoc]

private lemma bitEncode_listBool_len_bridge (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

private theorem isPolyTime_listBoolToRaw : IsPolyTime (fun l : List Bool => RawBits.mk l) := by
  refine ⟨{
    tm := listBoolToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun s => ?_
  }, fun _ => inferInstance⟩
  change TM2OutputsInTime listBoolToRawTM (List.map (Equiv.refl Bool).invFun (bitEncode s))
    (some (List.map (Equiv.refl Bool).invFun s))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode s).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList listBoolToRawTM (bitEncode s) = mkRaw2Cfg (some 0) (bitEncode s) [] := rfl
  have hhalt : mkRaw2Cfg none s [] = haltList listBoolToRawTM s := rfl
  have hp0 := listBoolToRaw_phase0 s []
  rw [List.append_nil] at hp0
  have hp1 := listBoolToRaw_phase1 s.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp1
  let e0 : EvalsTo listBoolToRawTM.step (initList listBoolToRawTM (bitEncode s))
      (some (mkRaw2Cfg (some 1) [] s.reverse)) :=
    ⟨s.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo listBoolToRawTM.step (mkRaw2Cfg (some 1) [] s.reverse)
      (some (haltList listBoolToRawTM s)) :=
    ⟨s.reverse.length + 1, hp1⟩
  refine ⟨EvalsTo.trans listBoolToRawTM.step _ _ _ e0 e1, ?_⟩
  dsimp only [e0, e1, EvalsTo.trans]
  rw [List.length_reverse, bitEncode_listBool_len_bridge]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega


/-! ### Extra Reusable `IsPolyTime` Combinators for `ℕ`, `Bool`, and `List` -/

theorem isPolyTime_maxNat : IsPolyTime (fun p : ℕ × ℕ => max p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_snd isPolyTime_fst
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.2 else p.1) =
      (fun p : ℕ × ℕ => max p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_minNat : IsPolyTime (fun p : ℕ × ℕ => min p.1 p.2) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) :=
    isPolyTime_ite isPolyTime_leNat isPolyTime_fst isPolyTime_snd
  have heq : (fun p : ℕ × ℕ => if decide (p.1 ≤ p.2) then p.1 else p.2) =
      (fun p : ℕ × ℕ => min p.1 p.2) := by
    funext ⟨a, b⟩
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]
  exact heq ▸ h1

theorem isPolyTime_eqBool : IsPolyTime (fun p : Bool × Bool => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else !p.2) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_comp isPolyTime_snd isPolyTime_not)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else !p.2) =
      (fun p : Bool × Bool => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_isEmpty {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.isEmpty) := by
  have h1 : IsPolyTime (fun xs : List α => decide (xs.length = 0)) :=
    isPolyTime_comp (isPolyTime_pair isPolyTime_listLength (isPolyTime_const (0 : ℕ))) isPolyTime_eqNat
  have heq : (fun xs : List α => decide (xs.length = 0)) = (fun xs : List α => xs.isEmpty) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_reverse {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.reverse) := by
  have hStep : IsPolyTime (fun q : (Bool × List α) × α => [q.2] ++ q.1.2) :=
    isPolyTime_comp
      (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
      isPolyTime_append
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (acc : List α) (x : α) => [x] ++ acc) ([] : List α)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ([] : List α)) hStep Polynomial.X ?_
    intro a done rem
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    have hlenRev : ∀ (l : List α), (bitEncode l.reverse).length = (bitEncode l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x t ih =>
        rw [List.reverse_cons, bitEncode_append, List.length_append, bitEncode_cons, bitEncode_cons,
          bitEncode_nil, List.length_append, List.length_append, List.length_nil, ih]
        omega
    change (bitEncode (done.foldl (fun (acc : List α) (x : α) => [x] ++ acc) [])).length ≤ _
    rw [hrev, List.append_nil, hlenRev]
    simp only [Polynomial.eval_X, bitEncode_pair, List.length_append, bitEncode_append]
    omega
  have hRun := isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold
  have heq : (fun xs : List α => xs.foldl (fun (acc : List α) (x : α) => [x] ++ acc) []) =
      (fun xs : List α => xs.reverse) := by
    funext xs
    have hrev : ∀ (l acc : List α),
        l.foldl (fun (acc : List α) (x : α) => [x] ++ acc) acc = l.reverse ++ acc := by
      intro l
      induction l with
      | nil => intro acc; rfl
      | cons x t ih => intro acc; simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (x :: acc)
    rw [hrev, List.append_nil]
  exact heq ▸ hRun

theorem isPolyTime_tail {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.tail) := by
  have hStep : IsPolyTime (fun q : (Bool × (Bool × List α)) × α =>
      if q.1.2.1 then (true, q.1.2.2 ++ [q.2]) else (true, ([] : List α))) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_const true)
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
            (isPolyTime_comp isPolyTime_snd isPolyTime_singleton))
          isPolyTime_append))
      (isPolyTime_const (true, ([] : List α)))
  have hspec : ∀ (xs : List α),
      xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []) =
      (match xs with | [] => (false, []) | _ :: t => (true, t)) := by
    intro xs
    cases xs with
    | nil => rfl
    | cons x t =>
      simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      have haux : ∀ (l acc : List α),
          l.foldl (fun (st : Bool × List α) (y : α) =>
            if st.1 then (true, st.2 ++ [y]) else (true, [])) (true, acc) = (true, acc ++ l) := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons y yt ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
      simpa using haux t []
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (false, ([] : List α))) hStep
      (Polynomial.X + Polynomial.C 4) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : Bool × List α) (x : α) =>
      if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, []))).length ≤ _
    rw [hspec done]
    cases done with
    | nil =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, bitEncode_nil, List.length_nil,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    | cons x t =>
      simp only [bitEncode_pair_len, bitEncode_bool_len, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, bitEncode_append, bitEncode_cons, List.length_append]
      omega
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : Bool × List α) (x : α) =>
        if st.1 then (true, st.2 ++ [x]) else (true, [])) (false, [])).2) =
      (fun xs : List α => xs.tail) := by
    funext xs; rw [hspec xs]; cases xs <;> rfl
  exact heq ▸ hRun

theorem isPolyTime_headD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun xs : List α => xs.headD d) := by
  have h1 := isPolyTime_comp (isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ)))
    (isPolyTime_listGetD d)
  have heq : (fun xs : List α => xs[0]?.getD d) = (fun xs : List α => xs.headD d) := by
    funext xs; cases xs <;> rfl
  exact heq ▸ h1

theorem isPolyTime_zipIdx {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.zipIdx) := by
  have hStep : IsPolyTime (fun q : (Bool × (ℕ × List (α × ℕ))) × α =>
      (q.1.2.1 + 1, q.1.2.2 ++ [(q.2, q.1.2.1)])) :=
    isPolyTime_pair
      (isPolyTime_comp
        (f := fun q : (Bool × (ℕ × List (α × ℕ))) × α => (q.1.2.1, (1 : ℕ)))
        (g := fun p : ℕ × ℕ => p.1 + p.2)
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          (isPolyTime_const (1 : ℕ)))
        isPolyTime_addNat)
      (isPolyTime_comp
        (isPolyTime_pair
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          (isPolyTime_comp
            (isPolyTime_pair isPolyTime_snd
              (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
            isPolyTime_singleton))
        isPolyTime_append)
  have hspec : ∀ (xs : List α) (k : ℕ) (acc : List (α × ℕ)),
      xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (k, acc) =
      (k + xs.length, acc ++ xs.zipIdx k) := by
    intro xs
    induction xs with
    | nil => intro k acc; simp
    | cons x t ih =>
      intro k acc
      simp only [List.foldl_cons, List.zipIdx_cons, List.length_cons, ih, List.append_assoc,
        List.singleton_append]
      congr 1; omega
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), ([] : List (α × ℕ)))) hStep
      (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 10 * Polynomial.X + Polynomial.C 10) ?_
    intro a done rem
    change (bitEncode (done.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) =>
      (st.1 + 1, st.2 ++ [(x, st.1)])) (0, []))).length ≤ _
    rw [hspec done 0 [], zero_add, List.nil_append]
    set N := (bitEncode (a, done ++ rem)).length
    have hdoneN : (bitEncode done).length ≤ N := by
      simp only [N, bitEncode_pair_len, bitEncode_append, List.length_append]; omega
    have hlenN : done.length ≤ N := le_trans (list_length_le_bitEncode_length done) hdoneN
    have hzipLen : ∀ (l : List α) (k : ℕ), k + l.length ≤ N →
        (bitEncode (l.zipIdx k)).length ≤ 2 * (bitEncode l).length + l.length * (2 * N + 3) := by
      intro l
      induction l with
      | nil => intro _ _; simp [bitEncode_nil]
      | cons x t ihl =>
        intro k hk
        rw [List.zipIdx_cons, bitEncode_cons, bitEncode_cons, List.length_append, List.length_append,
          length_delimit, length_delimit, bitEncode_pair_len]
        have hklt : k < 2 ^ N := lt_of_lt_of_le (by simp at hk; omega) (le_of_lt Nat.lt_two_pow_self)
        have hkb : (bitEncode k).length ≤ N := by
          rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hklt
        have hrec := ihl (k + 1) (by simp at hk; omega)
        simp only [List.length_cons]
        nlinarith
    have hz := hzipLen done 0 (by omega)
    have hdn : (bitEncode done.length).length ≤ N := by
      rw [bitEncode_nat_eq]
      exact encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hlenN Nat.lt_two_pow_self)
    rw [bitEncode_pair_len]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hRun := isPolyTime_comp (isPolyTime_comp (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) hFold) isPolyTime_snd
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : ℕ × List (α × ℕ)) (x : α) => (st.1 + 1, st.2 ++ [(x, st.1)])) (0, [])).2) =
      (fun xs : List α => xs.zipIdx) := by
    funext xs; rw [hspec xs 0 [], List.nil_append]
  exact heq ▸ hRun


def FinTM2PolyFun (g : List Bool → List Bool) : Prop :=
  ∃ M : TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode g,
    ∀ k, Finite (M.tm.Γ k)

theorem finTM2PolyFun_of_isPolyTime {g : List Bool → List Bool} (hg : IsPolyTime g) :
    FinTM2PolyFun g := by
  have hcomp : IsPolyTime (fun x : RawBits => RawBits.mk (g x.val)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_rawToListBool hg) isPolyTime_listBoolToRaw
  rcases hcomp with ⟨M, hFin⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }, hFin⟩

end OMA.TwoHalfH2.PolyBridge

/-! ## Part 2: Exact Two-Way Simulation Bridge `FP ↔ IsPolyTime` -/

namespace OMA.TwoHalfH2.FPBridge

open Computability Turing StateTransition
open OMA.TwoHalfH2.PT OMA.TwoHalfH2.PT.BitstringEncoding
open OMA.TwoHalfH2.PT.ComplexityTheory OMA.TwoHalfH2.PT.PolyTimeLib OMA.TwoHalfH2.PT.PolyTimeRatLib
open OMA.TwoHalfH2.PolyBridge
open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### 2A. Helper combinators (`cons`, `powList`, `polyFuel`, `listEq`, `sim` monotonicity) -/

lemma isPolyTime_cons {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : α × List α => p.1 :: p.2) :=
  isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

lemma bitEncode_list_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_list_cons {α : Type} [BitstringEncoding α] (a : α) (xs : List α) :
    bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl

lemma bitEncode_list_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, bitEncode_list_cons, ih, List.append_assoc]

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_listBool_len (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [bitEncode_list_cons, List.length_append, length_delimit, bitEncode_bool_len,
      ih, List.length_cons]
    omega

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

def listAny (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc || b) false

def listAll (xs : List Bool) : Bool :=
  xs.foldl (fun acc b => acc && b) true

lemma listAny_foldl_eq (xs : List Bool) (init : Bool) :
    xs.foldl (fun acc b => acc || b) init = (init || xs.any id) := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.any_cons, id_eq, ih, Bool.or_assoc]

lemma listAll_foldl_eq (xs : List Bool) (init : Bool) :
    xs.foldl (fun acc b => acc && b) init = (init && xs.all id) := by
  induction xs generalizing init with
  | nil => simp
  | cons b xs ih =>
    simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]

lemma listAny_eq_true (xs : List Bool) : listAny xs = true ↔ true ∈ xs := by
  simp only [listAny, listAny_foldl_eq, Bool.false_or, List.any_eq_true, id_eq, exists_eq_right]

lemma listAll_eq_true (xs : List Bool) : listAll xs = true ↔ ∀ b ∈ xs, b = true := by
  simp only [listAll, listAll_foldl_eq, Bool.true_and, List.all_eq_true, id_eq]

lemma isPolyTime_listAny : IsPolyTime listAny := by
  have hstep : IsPolyTime (fun q : (Bool × Bool) × Bool => q.1.2 || q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_or
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => false) (isPolyTime_const false) hstep
    (Polynomial.C 1) (by
      intro a done rem
      simp only [bitEncode_bool_len, Polynomial.eval_C, le_refl])
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

lemma isPolyTime_listAll : IsPolyTime listAll := by
  have hstep : IsPolyTime (fun q : (Bool × Bool) × Bool => q.1.2 && q.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_and
  have hfold := isPolyTime_foldlCtx (init := fun _ : Bool => true) (isPolyTime_const true) hstep
    (Polynomial.C 1) (by
      intro a done rem
      simp only [bitEncode_bool_len, Polynomial.eval_C, le_refl])
  exact combineP (isPolyTime_const false) isPolyTime_id hfold

lemma isPolyTime_anyCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => listAny ((f x).map (fun b => p (x, b)))) :=
  isPolyTime_comp (isPolyTime_mapCtx hf hp) isPolyTime_listAny

lemma isPolyTime_allCtx {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => listAll ((f x).map (fun b => p (x, b)))) :=
  isPolyTime_comp (isPolyTime_mapCtx hf hp) isPolyTime_listAll

lemma isPolyTime_listEq {α : Type} [DecidableEq α] [BitstringEncoding α] (d : α)
    (heqA : IsPolyTime (fun p : α × α => decide (p.1 = p.2))) :
    IsPolyTime (fun p : List α × List α => decide (p.1 = p.2)) := by
  have hlen : IsPolyTime (fun p : List α × List α => decide (p.1.length = p.2.length)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_listLength)
      (isPolyTime_comp isPolyTime_snd isPolyTime_listLength) isPolyTime_eqNat
  have hind : IsPolyTime (fun p : List α × List α => List.range p.1.length) :=
    isPolyTime_comp (g := fun xs : List α => List.range xs.length) isPolyTime_fst isPolyTime_listIndices
  have hitem : IsPolyTime (fun q : (List α × List α) × ℕ =>
      decide (q.1.1[q.2]?.getD d = q.1.2[q.2]?.getD d)) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd (isPolyTime_listGetD d))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD d))
      heqA
  have hall := isPolyTime_allCtx hind hitem
  have hcomb : IsPolyTime (fun p : List α × List α =>
      decide (p.1.length = p.2.length) &&
        listAll ((List.range p.1.length).map (fun i => decide (p.1[i]?.getD d = p.2[i]?.getD d)))) :=
    combineP hlen hall isPolyTime_and
  have hfun : (fun p : List α × List α =>
      decide (p.1.length = p.2.length) &&
        listAll ((List.range p.1.length).map (fun i => decide (p.1[i]?.getD d = p.2[i]?.getD d)))) =
      (fun p : List α × List α => decide (p.1 = p.2)) := by
    funext ⟨xs, ys⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, listAll_eq_true, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hlen, hall⟩
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have h := hall (decide (xs[i]?.getD d = ys[i]?.getD d)) ⟨i, hi1, rfl⟩
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some,
        decide_eq_true_eq] at h
      exact h
    · rintro rfl
      refine ⟨rfl, ?_⟩
      rintro b ⟨i, hi, rfl⟩
      simp
  exact hfun ▸ hcomb

lemma isPolyTime_eqListNat : IsPolyTime (fun p : List ℕ × List ℕ => decide (p.1 = p.2)) :=
  isPolyTime_listEq 0 isPolyTime_eqNat

lemma isPolyTime_eqListBool : IsPolyTime (fun p : List Bool × List Bool => decide (p.1 = p.2)) :=
  isPolyTime_listEq false isPolyTime_eqBool

def powList (xs : List Bool) : ℕ → List Bool
  | 0 => [false]
  | r + 1 => xs.flatMap (fun _ => powList xs r)

lemma powList_length (xs : List Bool) (r : ℕ) : (powList xs r).length = xs.length ^ r := by
  induction r with
  | zero => simp [powList]
  | succ r ih =>
    simp only [powList, List.length_flatMap, ih, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.pow_succ, Nat.mul_comm]

lemma isPolyTime_powList (r : ℕ) : IsPolyTime (fun xs : List Bool => powList xs r) := by
  induction r with
  | zero => exact isPolyTime_const [false]
  | succ r ih => exact isPolyTime_flatMapCtx isPolyTime_id (isPolyTime_comp isPolyTime_fst ih)

def polyFuel (B k : ℕ) (w : List Bool) : List Bool :=
  (List.replicate B false).flatMap (fun _ => powList (false :: w) k)

lemma polyFuel_length (B k : ℕ) (w : List Bool) :
    (polyFuel B k w).length = polyBound B k w.length := by
  simp only [polyFuel, List.length_flatMap, powList_length, List.length_cons, List.map_const',
    List.length_replicate, List.sum_replicate, smul_eq_mul, polyBound]

lemma isPolyTime_polyFuel (B k : ℕ) : IsPolyTime (polyFuel B k) :=
  isPolyTime_flatMapCtx (isPolyTime_const (List.replicate B false))
    (isPolyTime_comp
      (combineP (isPolyTime_const false) isPolyTime_fst isPolyTime_cons)
      (isPolyTime_powList k))

lemma sim_mono (M : TM) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (r : ℕ → Bool) (cfg : Config M) {out : List Bool}
    (h : sim M t₁ r cfg = some out) : sim M t₂ r cfg = some out := by
  induction t₁ generalizing t₂ r cfg with
  | zero => simp [sim] at h
  | succ t₁ ih =>
    cases t₂ with
    | zero => omega
    | succ t₂ =>
      simp only [sim] at h ⊢
      cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) (r 0) with
      | halt => rw [htab] at h; exact h
      | step next wr mv o =>
        rw [htab] at h
        exact ih (by omega) _ _ h

/-! ### 2B. Direction 1: `isPolyTime_of_FP : FP f → IsPolyTime f` -/

abbrev ZTape := List ℕ × List ℕ

def moveCode : Move → ℕ
  | .left => 0
  | .stay => 1
  | .right => 2

def moveHead (h : ℤ) : Move → ℤ
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def zStep (t : ZTape) (sym mv : ℕ) : ZTape :=
  if decide (mv = 0) then
    (t.1.tail, t.1.headD 0 :: sym :: t.2.tail)
  else if decide (mv = 1) then
    (t.1, sym :: t.2.tail)
  else
    (sym :: t.1, t.2.tail)

def zCell (head : ℤ) (t : ZTape) (pos : ℤ) : ℕ :=
  if head ≤ pos then t.2[(pos - head).toNat]?.getD 0
  else t.1[(head - 1 - pos).toNat]?.getD 0

lemma zCell_head (head : ℤ) (t : ZTape) : zCell head t head = t.2.headD 0 := by
  simp only [zCell, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  cases t.2 <;> rfl

lemma getElem?_tail_nat (xs : List ℕ) (k : ℕ) : xs.tail[k]? = xs[k + 1]? := by
  cases xs with
  | nil => simp
  | cons a rest => rfl

lemma zCell_zStep (head : ℤ) (t : ZTape) (sym : ℕ) (mv : Move) (pos : ℤ) :
    zCell (moveHead head mv) (zStep t sym (moveCode mv)) pos =
      if pos = head then sym else zCell head t pos := by
  cases mv with
  | stay =>
    simp only [moveHead, moveCode, zStep, show (1 : ℕ) ≠ 0 by omega, decide_false,
      Bool.false_eq_true, decide_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph; simp
    · by_cases hle : head ≤ pos
      · simp only [hph, ↓reduceIte, hle]
        generalize hk : (pos - head).toNat - 1 = k
        have hsub : (pos - head).toNat = k + 1 := by omega
        rw [hsub, List.getElem?_cons_succ, getElem?_tail_nat]
      · simp [hph, hle]
  | right =>
    simp only [moveHead, moveCode, zStep, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      decide_false, Bool.false_eq_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph
      have hnot : ¬ (pos + 1 ≤ pos) := by omega
      simp [hnot]
    · by_cases hle : head + 1 ≤ pos
      · have hle0 : head ≤ pos := by omega
        have hsub : (pos - (head + 1)).toNat + 1 = (pos - head).toNat := by omega
        simp only [hph, ↓reduceIte, hle, hle0, getElem?_tail_nat, hsub]
      · have hnot0 : ¬ (head ≤ pos) := by omega
        have hsub : (head + 1 - 1 - pos).toNat = (head - 1 - pos).toNat + 1 := by omega
        simp only [hph, ↓reduceIte, hle, hnot0, hsub, List.getElem?_cons_succ]
  | left =>
    simp only [moveHead, moveCode, zStep, decide_true, ↓reduceIte, zCell]
    by_cases hph : pos = head
    · subst hph
      have hle : pos - 1 ≤ pos := by omega
      simp [hle]
    · by_cases hpm1 : pos = head - 1
      · subst hpm1
        have hle : head - 1 ≤ head - 1 := le_rfl
        have hnot : ¬ (head ≤ head - 1) := by omega
        have hz : (head - 1 - (head - 1)).toNat = 0 := by omega
        simp only [hph, ↓reduceIte, hle, hnot, hz, List.getElem?_cons_zero, Option.getD_some]
        cases t.1 <;> rfl
      · by_cases hle : head - 1 ≤ pos
        · have hle0 : head ≤ pos := by omega
          simp only [hph, ↓reduceIte, hle, hle0]
          generalize hk : (pos - head).toNat - 1 = k
          have hsub : (pos - (head - 1)).toNat = k + 2 := by omega
          have hpos : (pos - head).toNat = k + 1 := by omega
          rw [hsub, hpos, List.getElem?_cons_succ, List.getElem?_cons_succ, getElem?_tail_nat]
        · have hnot0 : ¬ (head ≤ pos) := by omega
          have hsub : (head - 1 - 1 - pos).toNat + 1 = (head - 1 - pos).toNat := by omega
          simp only [hph, ↓reduceIte, hle, hnot0, getElem?_tail_nat, hsub]

lemma isPolyTime_zStep : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => zStep p.1 p.2.1 p.2.2) := by
  have ht1 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_fst
  have ht2 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hsym : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.1) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hmv : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.2) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have ht1Tail : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1.tail) :=
    isPolyTime_comp ht1 isPolyTime_tail
  have ht1Head : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.1.headD 0) :=
    isPolyTime_comp ht1 (isPolyTime_headD 0)
  have ht2Tail : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.1.2.tail) :=
    isPolyTime_comp ht2 isPolyTime_tail
  have hSymT2 : IsPolyTime (fun p : ZTape × (ℕ × ℕ) => p.2.1 :: p.1.2.tail) :=
    combineP hsym ht2Tail isPolyTime_cons
  exact isPolyTime_ite (combineP hmv (isPolyTime_const 0) isPolyTime_eqNat)
    (isPolyTime_pair ht1Tail (combineP ht1Head hSymT2 isPolyTime_cons))
    (isPolyTime_ite (combineP hmv (isPolyTime_const 1) isPolyTime_eqNat)
      (isPolyTime_pair ht1 hSymT2)
      (isPolyTime_pair (combineP hsym ht1 isPolyTime_cons) ht2Tail))

abbrev TransOut := Bool × (ℕ × (List (ℕ × ℕ) × (Bool × Bool)))

def encodeAction {M : TM} :
    Action (Fin (M.states + 1)) (Fin (M.symbols + 3)) (Fin (M.tapes + 1)) → TransOut
  | .halt => (true, (0, ([], (false, false))))
  | .step next wr mv out =>
    (false, (next.val,
      ((List.finRange (M.tapes + 1)).map (fun i => ((wr i).val, moveCode (mv i))),
       match out with
       | none => (false, false)
       | some b => (true, b))))

noncomputable def transEntries (M : TM) : List ((ℕ × List ℕ) × TransOut) :=
  (Finset.univ : Finset (Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)))).toList.map
    (fun p => ((p.1.val, (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)),
      encodeAction (M.table p.1 p.2 false)))

def lookupTrans (entries : List ((ℕ × List ℕ) × TransOut)) (key : ℕ × List ℕ) : TransOut :=
  entries.foldl (fun acc e => if decide (e.1 = key) then e.2 else acc)
    (true, (0, ([], (false, false))))

lemma isPolyTime_lookupTrans (entries : List ((ℕ × List ℕ) × TransOut)) :
    IsPolyTime (lookupTrans entries) := by
  have hgen : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (init : ℕ × List ℕ → TransOut),
      IsPolyTime init →
      IsPolyTime (fun key => es.foldl (fun acc e => if decide (e.1 = key) then e.2 else acc) (init key)) := by
    intro es
    induction es with
    | nil => intro init hinit; exact hinit
    | cons e rest ih =>
      intro init hinit
      have hcond : IsPolyTime (fun key : ℕ × List ℕ => decide (e.1 = key)) := by
        have h1 : IsPolyTime (fun key : ℕ × List ℕ =>
            decide (e.1.1 = key.1) && decide (e.1.2 = key.2)) :=
          combineP
            (combineP (isPolyTime_const e.1.1) isPolyTime_fst isPolyTime_eqNat)
            (combineP (isPolyTime_const e.1.2) isPolyTime_snd isPolyTime_eqListNat)
            isPolyTime_and
        have heq : (fun key : ℕ × List ℕ => decide (e.1.1 = key.1) && decide (e.1.2 = key.2)) =
            (fun key : ℕ × List ℕ => decide (e.1 = key)) := by
          funext ⟨a, b⟩; apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]
        exact heq ▸ h1
      exact ih (fun key => if decide (e.1 = key) then e.2 else init key)
        (isPolyTime_ite hcond (isPolyTime_const e.2) hinit)
  exact hgen entries (fun _ => (true, (0, ([], (false, false))))) (isPolyTime_const _)

lemma lookupTrans_transEntries (M : TM) (q : Fin (M.states + 1))
    (syms : Fin (M.tapes + 1) → Fin (M.symbols + 3)) :
    lookupTrans (transEntries M) (q.val, (List.finRange (M.tapes + 1)).map (fun i => (syms i).val)) =
      encodeAction (M.table q syms false) := by
  let key := (q.val, (List.finRange (M.tapes + 1)).map (fun i => (syms i).val))
  let target := encodeAction (M.table q syms false)
  have hkeyInj : ∀ p : Fin (M.states + 1) × (Fin (M.tapes + 1) → Fin (M.symbols + 3)),
      (p.1.val, (List.finRange (M.tapes + 1)).map (fun i => (p.2 i).val)) = key → p = (q, syms) := by
    rintro ⟨q', syms'⟩ heq
    rcases Prod.mk.inj heq with ⟨hq, hs⟩
    have hq' : q' = q := Fin.ext hq
    have hs' : syms' = syms := by
      funext i
      have hget := congrArg (fun l : List ℕ => l[i.val]?) hs
      rw [List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem?_eq_getElem (by simp [i.isLt]),
        List.getElem_map, List.getElem_map, List.getElem_finRange] at hget
      simp only [Fin.cast_mk, Fin.eta] at hget
      exact Fin.ext (Option.some.inj hget)
    exact Prod.ext hq' hs'
  have hmem : (key, target) ∈ transEntries M := by
    unfold transEntries
    rw [List.mem_map]
    exact ⟨(q, syms), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have huniq : ∀ e ∈ transEntries M, e.1 = key → e.2 = target := by
    intro e he h1
    unfold transEntries at he
    rw [List.mem_map] at he
    obtain ⟨p, _, rfl⟩ := he
    have hp := hkeyInj p h1
    subst hp
    rfl
  have hfold : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (acc : TransOut),
      (∀ e ∈ es, e.1 = key → e.2 = target) →
      (acc = target ∨ (key, target) ∈ es) →
      es.foldl (fun a e => if decide (e.1 = key) then e.2 else a) acc = target := by
    intro es
    induction es with
    | nil => intro acc _ h; rcases h with rfl | h; rfl; cases h
    | cons e rest ih =>
      intro acc hu h
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      by_cases hek : e.1 = key
      · left; simp [hek, hu e (List.mem_cons_self ..) hek]
      · simp only [hek, decide_false, Bool.false_eq_true, ↓reduceIte]
        rcases h with rfl | hm
        · left; rfl
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact absurd rfl hek
          · right; exact hm'
  exact hfold (transEntries M) _ huniq (Or.inr hmem)

abbrev SimState := (Bool × ℕ) × (List ZTape × List Bool)

noncomputable def simStep (M : TM) (st : SimState) : SimState :=
  if st.1.1 then st
  else
    let key : ℕ × List ℕ := (st.1.2, st.2.1.map (fun t => t.2.headD 0))
    let tr := lookupTrans (transEntries M) key
    if tr.1 then
      ((true, st.1.2), st.2)
    else
      let newTapes := (List.range (M.tapes + 1)).map (fun i =>
        let t := st.2.1[i]?.getD ([], [])
        let act := tr.2.2.1[i]?.getD (0, 1)
        zStep t act.1 act.2)
      let newOut := if tr.2.2.2.1 then tr.2.2.2.2 :: st.2.2 else st.2.2
      ((false, tr.2.1), (newTapes, newOut))

def simInit (M : TM) (w : List Bool) : SimState :=
  let tape0 : ZTape := ([], w.map (fun b => if b then 2 else 1))
  let tapes : List ZTape := (List.range (M.tapes + 1)).map (fun i =>
    if decide (i = 0) then tape0 else ([], []))
  ((false, 0), (tapes, []))

def RepSimState (M : TM) (st : SimState) (cfg : Config M) : Prop :=
  st.1.1 = false ∧
  st.1.2 = cfg.q.val ∧
  st.2.1.length = M.tapes + 1 ∧
  st.2.2 = cfg.revOutput ∧
  ∀ (i : Fin (M.tapes + 1)) (pos : ℤ),
    zCell (cfg.head i) (st.2.1[i.val]?.getD ([], [])) pos = (cfg.cells i pos).val

lemma repSimState_init (M : TM) (w : List Bool) : RepSimState M (simInit M w) (initial M w) := by
  refine ⟨rfl, rfl, by simp [simInit], rfl, ?_⟩
  intro i pos
  simp only [simInit, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
    initial, zCell]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    simp only [Fin.val_zero, decide_true, ↓reduceIte, true_and, sub_zero]
    by_cases hpos : 0 ≤ pos
    · simp only [hpos, ↓reduceIte, List.getElem?_map]
      cases hw : w[pos.toNat]? with
      | none => simp
      | some b =>
        cases b
        · simp [Nat.mod_eq_of_lt (show 1 < M.symbols + 3 by omega)]
        · simp [Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
    · simp [hpos]
  · have hi0 : i ≠ 0 := fun h => hi (congrArg Fin.val h)
    simp [hi, hi0]

lemma simStep_halted (M : TM) (st : SimState) (h : st.1.1 = true) : simStep M st = st := by
  simp [simStep, h]

lemma simStep_iter_halted (M : TM) (t : ℕ) (st : SimState) (h : st.1.1 = true) :
    (simStep M)^[t] st = st := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, simStep_halted M st h, ih]

lemma simStep_spec (M : TM) (t : ℕ) (st : SimState) (cfg : Config M) {out : List Bool}
    (hrep : RepSimState M st cfg)
    (hsim : sim M t (fun _ => false) cfg = some out) :
    ((simStep M)^[t] st).1.1 = true ∧ ((simStep M)^[t] st).2.2.reverse = out := by
  induction t generalizing st cfg with
  | zero => simp [sim] at hsim
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    simp only [sim] at hsim
    have hkey : (st.1.2, st.2.1.map (fun tp => tp.2.headD 0)) =
        (cfg.q.val, (List.finRange (M.tapes + 1)).map (fun i => (cfg.cells i (cfg.head i)).val)) := by
      refine Prod.ext hrep.2.1 ?_
      apply List.ext_getElem (by simp [hrep.2.2.1])
      intro j hj1 hj2
      have hj : j < M.tapes + 1 := by simp [hrep.2.2.1] at hj1; omega
      simp only [List.getElem_map, List.getElem_finRange]
      have hc := hrep.2.2.2.2 ⟨j, hj⟩ (cfg.head ⟨j, hj⟩)
      rw [zCell_head, List.getElem?_eq_getElem (hrep.2.2.1.symm ▸ hj), Option.getD_some] at hc
      exact hc
    cases htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false with
    | halt =>
      rw [htab] at hsim
      have hout : cfg.revOutput.reverse = out := Option.some.inj hsim
      have hst1 : simStep M st = ((true, st.1.2), st.2) := by
        unfold simStep
        dsimp only
        rw [if_neg (by rw [hrep.1]; decide), hkey, lookupTrans_transEntries, htab]
        rfl
      rw [hst1, simStep_iter_halted M t _ rfl]
      exact ⟨rfl, by rw [hrep.2.2.2.1, hout]⟩
    | step next wr mv o =>
      rw [htab] at hsim
      have hst1 : simStep M st =
          ((false, next.val),
           ((List.range (M.tapes + 1)).map (fun i =>
              let tp := st.2.1[i]?.getD ([], [])
              let act := ((List.finRange (M.tapes + 1)).map (fun j => ((wr j).val, moveCode (mv j))))[i]?.getD (0, 1)
              zStep tp act.1 act.2),
            o.toList ++ st.2.2)) := by
        unfold simStep
        dsimp only
        rw [if_neg (by rw [hrep.1]; decide), hkey, lookupTrans_transEntries, htab]
        cases o <;> rfl
      rw [hst1]
      apply ih _ _ _ hsim
      refine ⟨rfl, rfl, by simp, ?_, ?_⟩
      · cases o <;> simp [hrep.2.2.2.1]
      · intro i pos
        simp only [List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
        have hact : (List.finRange (M.tapes + 1))[i.val]? = some i := by
          rw [List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]; rfl
        rw [hact, Option.map_some, Option.getD_some]
        have hz := zCell_zStep (cfg.head i) (st.2.1[i.val]?.getD ([], [])) (wr i).val (mv i) pos
        rw [hrep.2.2.2.2 i pos] at hz
        cases hmv : mv i <;>
          (rw [hmv] at hz; simp only [moveHead] at hz; dsimp only; rw [hz];
           by_cases hpos : pos = cfg.head i <;> simp [hpos])

lemma isPolyTime_simStep (M : TM) : IsPolyTime (simStep M) := by
  have hKey : IsPolyTime (fun st : SimState => (st.1.2, st.2.1.map (fun t => t.2.headD 0))) :=
    isPolyTime_pair
      (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
        (isPolyTime_map (isPolyTime_comp isPolyTime_snd (isPolyTime_headD 0))))
  have hTr : IsPolyTime (fun st : SimState =>
      lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0))) :=
    isPolyTime_comp hKey (isPolyTime_lookupTrans (transEntries M))
  have hTapes : IsPolyTime (fun st : SimState =>
      (List.range (M.tapes + 1)).map (fun i =>
        let t := st.2.1[i]?.getD ([], [])
        let act := (lookupTrans (transEntries M)
          (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1)
        zStep t act.1 act.2)) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range (M.tapes + 1)))
      (isPolyTime_comp
        (isPolyTime_pair
          (combineP (isPolyTime_comp isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_fst))
            isPolyTime_snd (isPolyTime_listGetD ([], [])))
          (combineP
            (isPolyTime_comp isPolyTime_fst
              (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd) isPolyTime_snd)
                isPolyTime_fst))
            isPolyTime_snd (isPolyTime_listGetD (0, 1))))
        isPolyTime_zStep)
  have hOut : IsPolyTime (fun st : SimState =>
      if (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.2.1
      then (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.2.2 :: st.2.2
      else st.2.2) :=
    isPolyTime_ite
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd)
        isPolyTime_snd) isPolyTime_snd) isPolyTime_fst)
      (combineP
        (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd)
          isPolyTime_snd) isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_cons)
      (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
  exact isPolyTime_ite
    (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
    isPolyTime_id
    (isPolyTime_ite
      (isPolyTime_comp hTr isPolyTime_fst)
      (isPolyTime_pair (isPolyTime_pair (isPolyTime_const true) (isPolyTime_comp isPolyTime_fst isPolyTime_snd))
        isPolyTime_snd)
      (isPolyTime_pair
        (isPolyTime_pair (isPolyTime_const false)
          (isPolyTime_comp (isPolyTime_comp hTr isPolyTime_snd) isPolyTime_fst))
        (isPolyTime_pair hTapes hOut)))

lemma isPolyTime_simInit (M : TM) : IsPolyTime (simInit M) := by
  have hTape0 : IsPolyTime (fun w : List Bool => (([] : List ℕ), w.map (fun b => if b then 2 else 1))) :=
    isPolyTime_pair (isPolyTime_const [])
      (isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const 2) (isPolyTime_const 1)))
  have hTapes : IsPolyTime (fun w : List Bool =>
      (List.range (M.tapes + 1)).map (fun i =>
        if decide (i = 0) then (([] : List ℕ), w.map (fun b => if b then 2 else 1)) else ([], []))) :=
    isPolyTime_mapCtx (isPolyTime_const (List.range (M.tapes + 1)))
      (isPolyTime_ite
        (combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat)
        (isPolyTime_comp isPolyTime_fst hTape0)
        (isPolyTime_const ([], [])))
  exact isPolyTime_pair (isPolyTime_const (false, 0)) (isPolyTime_pair hTapes (isPolyTime_const []))

lemma bitEncode_listNat_bound (xs : List ℕ) (B : ℕ) (hB : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ (2 * B + 1) * xs.length := by
  induction xs with
  | nil => simp [bitEncode_list_nil]
  | cons a rest ih =>
    rw [bitEncode_list_cons, List.length_append, length_delimit, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hr := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

lemma bitEncode_simState_bound (M : TM) (st : SimState) (L : ℕ)
    (hq : st.1.2 ≤ M.states)
    (htlen : st.2.1.length = M.tapes + 1)
    (hcells : ∀ t ∈ st.2.1, t.1.length + t.2.length ≤ L ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2))
    (hout : st.2.2.length ≤ L) :
    let C := 2 * (M.symbols + 3) + 1
    (bitEncode st).length ≤ 20 * (M.states + 1) + 20 * (M.tapes + 1) * (4 * C * L + 10) + 10 * L + 50 := by
  intro C
  have hsymBit : ∀ x : ℕ, x ≤ M.symbols + 2 → (bitEncode x).length ≤ M.symbols + 3 := by
    intro x hx
    rw [bitEncode_nat_eq]
    exact encodeNat_length_le_of_lt_two_pow x (M.symbols + 3)
      (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have hqBit : (bitEncode st.1.2).length ≤ M.states + 1 := by
    rw [bitEncode_nat_eq]
    exact encodeNat_length_le_of_lt_two_pow st.1.2 (M.states + 1)
      (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
  have htapesBit : ∀ ts : List ZTape,
      (∀ t ∈ ts, t.1.length + t.2.length ≤ L ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) →
      (bitEncode ts).length ≤ ts.length * (6 * C * L + 4) := by
    intro ts hts
    induction ts with
    | nil => simp [bitEncode_list_nil]
    | cons t rest ih =>
      rw [bitEncode_list_cons, List.length_append, length_delimit, bitEncode_pair_len,
        List.length_cons]
      have ht := hts t (List.mem_cons_self ..)
      have h1 : (bitEncode t.1).length ≤ C * t.1.length :=
        bitEncode_listNat_bound t.1 (M.symbols + 3) (fun x hx => hsymBit x (ht.2.1 x hx))
      have h2 : (bitEncode t.2).length ≤ C * t.2.length :=
        bitEncode_listNat_bound t.2 (M.symbols + 3) (fun x hx => hsymBit x (ht.2.2 x hx))
      have hr := ih (fun u hu => hts u (List.mem_cons_of_mem _ hu))
      have hCL : C * t.1.length + C * t.2.length ≤ C * L := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left C ht.1
      nlinarith
  have hT := htapesBit st.2.1 hcells
  rw [htlen] at hT
  rw [bitEncode_pair_len, bitEncode_pair_len, bitEncode_pair_len, bitEncode_bool_len,
    bitEncode_listBool_len]
  nlinarith

lemma simStep_preserves_bound (M : TM) (st : SimState) (L : ℕ)
    (hq : st.1.2 ≤ M.states)
    (htlen : st.2.1.length = M.tapes + 1)
    (hcells : ∀ t ∈ st.2.1, t.1.length + t.2.length ≤ L ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2))
    (hout : st.2.2.length ≤ L) :
    let st' := simStep M st
    st'.1.2 ≤ M.states ∧
    st'.2.1.length = M.tapes + 1 ∧
    (∀ t ∈ st'.2.1, t.1.length + t.2.length ≤ L + 2 ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
    st'.2.2.length ≤ L + 1 := by
  have hTrBound : ∀ (es : List ((ℕ × List ℕ) × TransOut)) (key : ℕ × List ℕ),
      (∀ e ∈ es, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2) →
      (lookupTrans es key).2.1 ≤ M.states ∧ ∀ p ∈ (lookupTrans es key).2.2.1, p.1 ≤ M.symbols + 2 := by
    intro es key hes
    unfold lookupTrans
    have hgen : ∀ (l : List ((ℕ × List ℕ) × TransOut)) (acc : TransOut),
        (acc.2.1 ≤ M.states ∧ ∀ p ∈ acc.2.2.1, p.1 ≤ M.symbols + 2) →
        (∀ e ∈ l, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2) →
        let r := l.foldl (fun a e => if decide (e.1 = key) then e.2 else a) acc
        r.2.1 ≤ M.states ∧ ∀ p ∈ r.2.2.1, p.1 ≤ M.symbols + 2 := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons e rest ih =>
        intro acc hacc hl
        simp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact hl e (List.mem_cons_self ..)
          · exact hacc
        · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact hgen es _ ⟨Nat.zero_le _, by simp⟩ hes
  have hTE : ∀ e ∈ transEntries M, e.2.2.1 ≤ M.states ∧ ∀ p ∈ e.2.2.2.1, p.1 ≤ M.symbols + 2 := by
    intro e he
    unfold transEntries at he
    rw [List.mem_map] at he
    obtain ⟨⟨q, syms⟩, _, rfl⟩ := he
    dsimp only
    cases M.table q syms false with
    | halt => exact ⟨Nat.zero_le _, by simp [encodeAction]⟩
    | step next wr mv o =>
      refine ⟨by dsimp only [encodeAction]; have := next.isLt; omega, ?_⟩
      intro p hp
      simp only [encodeAction, List.mem_map] at hp
      obtain ⟨j, _, rfl⟩ := hp
      have := (wr j).isLt; omega
  dsimp only [simStep]
  by_cases h1 : st.1.1 = true
  · rw [if_pos h1]
    refine ⟨hq, htlen, fun t ht => ?_, by omega⟩
    have h := hcells t ht; exact ⟨by omega, h.2⟩
  · rw [if_neg h1]
    by_cases h2 : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0))).1 = true
    · rw [if_pos h2]
      refine ⟨hq, htlen, fun t ht => ?_, by dsimp only; omega⟩
      have h := hcells t ht; exact ⟨by omega, h.2⟩
    · rw [if_neg h2]
      have htr := hTrBound (transEntries M) (st.1.2, st.2.1.map (fun t => t.2.headD 0)) hTE
      refine ⟨htr.1, by simp, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_map, List.mem_range] at ht
        obtain ⟨i, hi, rfl⟩ := ht
        have hti : st.2.1[i]?.getD ([], []) ∈ st.2.1 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem (by omega)
        have hc := hcells _ hti
        have hsym : ((lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1)).1 ≤
            M.symbols + 2 := by
          cases hg : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]? with
          | none => simp
          | some p =>
            rw [Option.getD_some]
            exact htr.2 p (List.mem_of_getElem? hg)
        generalize htp : st.2.1[i]?.getD ([], []) = tp at hc ⊢
        generalize hact : (lookupTrans (transEntries M) (st.1.2, st.2.1.map (fun tp => tp.2.headD 0))).2.2.1[i]?.getD (0, 1) = act at hsym ⊢
        unfold zStep
        have hhead : tp.1.headD 0 ≤ M.symbols + 2 := by
          cases h1l : tp.1 with
          | nil => simp
          | cons a rest => exact hc.2.1 a (by rw [h1l]; exact List.mem_cons_self ..)
        have ht1t : tp.1.tail.length ≤ tp.1.length := by cases tp.1 <;> simp
        have ht2t : tp.2.tail.length ≤ tp.2.length := by cases tp.2 <;> simp
        have ht1m : ∀ x ∈ tp.1.tail, x ≤ M.symbols + 2 := by
          intro x hx; exact hc.2.1 x (List.mem_of_mem_tail hx)
        have ht2m : ∀ x ∈ tp.2.tail, x ≤ M.symbols + 2 := by
          intro x hx; exact hc.2.2 x (List.mem_of_mem_tail hx)
        split_ifs
        · refine ⟨by simp; omega, ht1m, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hhead
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact hsym
            · exact ht2m x hx''
        · refine ⟨by simp; omega, hc.2.1, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsym
          · exact ht2m x hx'
        · refine ⟨by simp; omega, ?_, ht2m⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsym
          · exact hc.2.1 x hx'
      · dsimp only
        split_ifs <;> (try simp) <;> omega

private lemma simIter_bound (M : TM) (w done : List Bool) :
    let st := done.foldl (fun s _ => simStep M s) (simInit M w)
    st.1.2 ≤ M.states ∧ st.2.1.length = M.tapes + 1 ∧
    (∀ t ∈ st.2.1, t.1.length + t.2.length ≤ w.length + 2 * done.length ∧
      (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
    st.2.2.length ≤ w.length + 2 * done.length := by
  have hinit : (simInit M w).1.2 ≤ M.states ∧ (simInit M w).2.1.length = M.tapes + 1 ∧
      (∀ t ∈ (simInit M w).2.1, t.1.length + t.2.length ≤ w.length ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
      (simInit M w).2.2.length ≤ w.length := by
    refine ⟨Nat.zero_le _, by simp [simInit], ?_, by simp [simInit]⟩
    intro t ht
    simp only [simInit, List.mem_map, List.mem_range] at ht
    obtain ⟨i, _, rfl⟩ := ht
    split_ifs
    · refine ⟨by simp, by simp, ?_⟩
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp
  have hgen : ∀ (ds : List Bool) (s : SimState) (L : ℕ),
      s.1.2 ≤ M.states → s.2.1.length = M.tapes + 1 →
      (∀ t ∈ s.2.1, t.1.length + t.2.length ≤ L ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) →
      s.2.2.length ≤ L →
      let r := ds.foldl (fun acc _ => simStep M acc) s
      r.1.2 ≤ M.states ∧ r.2.1.length = M.tapes + 1 ∧
      (∀ t ∈ r.2.1, t.1.length + t.2.length ≤ L + 2 * ds.length ∧
        (∀ x ∈ t.1, x ≤ M.symbols + 2) ∧ (∀ x ∈ t.2, x ≤ M.symbols + 2)) ∧
      r.2.2.length ≤ L + 2 * ds.length := by
    intro ds
    induction ds with
    | nil =>
      intro s L h1 h2 h3 h4
      dsimp only [List.foldl_nil, List.length_nil]
      rw [Nat.mul_zero, Nat.add_zero]
      exact ⟨h1, h2, h3, h4⟩
    | cons _ rest ih =>
      intro s L h1 h2 h3 h4
      dsimp only [List.foldl_cons, List.length_cons]
      have hs := simStep_preserves_bound M s L h1 h2 h3 h4
      have hr := ih (simStep M s) (L + 2) hs.1 hs.2.1 hs.2.2.1 (by omega)
      have heqL : L + 2 + 2 * rest.length = L + 2 * (rest.length + 1) := by omega
      rw [heqL] at hr
      exact hr
  exact hgen done (simInit M w) w.length hinit.1 hinit.2.1 hinit.2.2.1 hinit.2.2.2

private lemma simIter_bitEncode_bound (M : TM) (w done rem : List Bool) :
    let C := 2 * (M.symbols + 3) + 1
    let K0 := 20 * (M.states + 1) + 20 * (M.tapes + 1) * 10 + 50
    let K1 := 20 * (M.tapes + 1) * (4 * C) + 10
    (bitEncode (done.foldl (fun s _ => simStep M s) (simInit M w))).length ≤
      (Polynomial.C (2 * K1) * Polynomial.X + Polynomial.C K0).eval (bitEncode (w, done ++ rem)).length := by
  intro C K0 K1
  have hb := simIter_bound M w done
  have hbit := bitEncode_simState_bound M (done.foldl (fun s _ => simStep M s) (simInit M w))
    (w.length + 2 * done.length) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  have hwd : w.length + done.length ≤ (bitEncode (w, done ++ rem)).length := by
    rw [bitEncode_pair_len, bitEncode_listBool_len, bitEncode_listBool_len, List.length_append]
    omega
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
  have h1 : 20 * (M.states + 1) + 20 * (M.tapes + 1) * (4 * C * (w.length + 2 * done.length) + 10) +
      10 * (w.length + 2 * done.length) + 50 = K1 * (w.length + 2 * done.length) + K0 := by
    dsimp only [K0, K1]; ring
  have h2 : K1 * (w.length + 2 * done.length) ≤ 2 * K1 * (bitEncode (w, done ++ rem)).length := by
    calc K1 * (w.length + 2 * done.length)
        ≤ K1 * (2 * (bitEncode (w, done ++ rem)).length) := Nat.mul_le_mul_left K1 (by omega)
      _ = 2 * K1 * (bitEncode (w, done ++ rem)).length := by ring
  exact (hbit.trans_eq h1).trans (Nat.add_le_add_right h2 K0)

theorem isPolyTime_of_FP {f : List Bool → List Bool} (hf : FP f) : IsPolyTime f := by
  obtain ⟨M, B, k, hdet⟩ := hf
  let C := 2 * (M.symbols + 3) + 1
  let K0 := 20 * (M.states + 1) + 20 * (M.tapes + 1) * 10 + 50
  let K1 := 20 * (M.tapes + 1) * (4 * C) + 10
  let stepFn : (List Bool × SimState) × Bool → SimState := fun q => simStep M q.1.2
  have hStep : IsPolyTime stepFn :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) (isPolyTime_simStep M)
  have hFold : IsPolyTime (fun p : List Bool × List Bool =>
      p.2.foldl (fun s _ => simStep M s) (simInit M p.1)) :=
    isPolyTime_foldlCtx (init := simInit M) (step := stepFn) (isPolyTime_simInit M) hStep
      (Polynomial.C (2 * K1) * Polynomial.X + Polynomial.C K0)
      (fun w done rem => simIter_bitEncode_bound M w done rem)
  have hRun0 : IsPolyTime (fun w : List Bool =>
      (polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)) :=
    combineP (f := id) (g := polyFuel B k)
      (op := fun p : List Bool × List Bool => p.2.foldl (fun s _ => simStep M s) (simInit M p.1))
      isPolyTime_id (isPolyTime_polyFuel B k) hFold
  have hRun : IsPolyTime (fun w : List Bool =>
      ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2.reverse) :=
    isPolyTime_comp
      (f := fun w : List Bool => ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2)
      (g := List.reverse)
      (isPolyTime_comp
        (f := fun w : List Bool => ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2)
        (g := Prod.snd)
        (isPolyTime_comp
          (f := fun w : List Bool => (polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w))
          (g := Prod.snd) hRun0 isPolyTime_snd)
        isPolyTime_snd)
      isPolyTime_reverse
  have heq : (fun w : List Bool =>
      ((polyFuel B k w).foldl (fun s _ => simStep M s) (simInit M w)).2.2.reverse) = f := by
    funext w
    have hfoldIter : ∀ (ds : List Bool) (s : SimState),
        ds.foldl (fun acc _ => simStep M acc) s = (simStep M)^[ds.length] s := by
      intro ds
      induction ds with
      | nil => intro s; rfl
      | cons _ rest ih => intro s; simp [List.foldl_cons, ih, Function.iterate_succ_apply]
    rw [hfoldIter, polyFuel_length]
    exact (simStep_spec M (polyBound B k w.length) (simInit M w) (initial M w)
      (repSimState_init M w) (hdet w)).2
  exact heq ▸ hRun

/-! ### 2C. Direction 2: `FP_of_isPolyTime : IsPolyTime f → FP f` -/

private def stmtList {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | s@(.push _ _ q) => s :: stmtList q
  | s@(.pop _ _ q) => s :: stmtList q
  | s@(.peek _ _ q) => s :: stmtList q
  | s@(.load _ q) => s :: stmtList q
  | s@(.branch _ q₁ q₂) => s :: (stmtList q₁ ++ stmtList q₂)
  | s@(.goto _) => [s]
  | s@(.halt) => [s]

private def stmtCost {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 2 + stmtCost q
  | .pop _ _ q => 1 + stmtCost q
  | .peek _ _ q => 1 + stmtCost q
  | .load _ q => 1 + stmtCost q
  | .branch _ q₁ q₂ => 1 + max (stmtCost q₁) (stmtCost q₂)
  | .goto _ => 1
  | .halt => 1

private def stmtPushes2 {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes2 q
  | .pop _ _ q => stmtPushes2 q
  | .peek _ _ q => stmtPushes2 q
  | .load _ q => stmtPushes2 q
  | .branch _ q₁ q₂ => max (stmtPushes2 q₁) (stmtPushes2 q₂)
  | .goto _ => 0
  | .halt => 0

private lemma self_mem_stmtList {Γ : K → Type*} {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) :
    s ∈ stmtList s := by
  cases s <;> simp [stmtList]

private lemma stmtList_sub {Γ : K → Type*} {Λ σ : Type*} {s₁ s₂ : TM2.Stmt Γ Λ σ}
    (h : s₁ ∈ stmtList s₂) : ∀ x ∈ stmtList s₁, x ∈ stmtList s₂ := by
  induction s₂ with
  | push _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | pop _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | peek _ _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | load _ q ih =>
    simp only [stmtList, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · intro x hx; exact List.mem_cons.mp hx
    · intro x hx; exact Or.inr (ih h' x hx)
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [stmtList, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h₁ | h₂
    · intro x hx
      simp only [stmtList, List.mem_cons, List.mem_append] at hx
      exact hx
    · intro x hx; exact Or.inr (Or.inl (ih₁ h₁ x hx))
    · intro x hx; exact Or.inr (Or.inr (ih₂ h₂ x hx))
  | goto _ =>
    simp only [stmtList, List.mem_singleton] at h ⊢
    subst h; intro x hx; simpa [stmtList] using hx
  | halt =>
    simp only [stmtList, List.mem_singleton] at h ⊢
    subst h; intro x hx; simpa [stmtList] using hx

private inductive SimQ (tm : FinTM2) (allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ))
  | initScanRight
  | initCopyLeft
  | initPushSym (b : Bool)
  | run (st : {s // s ∈ allStmts}) (s : tm.σ)
  | pushWrite (k : tm.K) (a : tm.Γ k) (next : {s // s ∈ allStmts}) (s : tm.σ)
  | emitOut

private lemma simQ_finite (tm : FinTM2) (allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ))
    (hΓ : ∀ k, Finite (tm.Γ k)) : Finite (SimQ tm allStmts) := by
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.σ := tm.σFin
  have : ∀ k, Finite (tm.Γ k) := hΓ
  have : Finite {s // s ∈ allStmts} := Set.Finite.to_subtype (List.finite_toSet allStmts)
  let emb : SimQ tm allStmts →
      Unit ⊕ Unit ⊕ Bool ⊕ ({s // s ∈ allStmts} × tm.σ) ⊕
        ((k : tm.K) × (tm.Γ k × ({s // s ∈ allStmts} × tm.σ))) ⊕ Unit
    | .initScanRight => Sum.inl ()
    | .initCopyLeft => Sum.inr (Sum.inl ())
    | .initPushSym b => Sum.inr (Sum.inr (Sum.inl b))
    | .run st s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, s))))
    | .pushWrite k a nx s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, (a, (nx, s))⟩))))
    | .emitOut => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hinj : Function.Injective emb := by
    intro x y h
    cases x <;> cases y <;> simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rfl
    · rfl
    · rw [h]
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · rcases Sigma.mk.inj_iff.mp h with ⟨rfl, h2⟩
      have h3 := eq_of_heq h2
      rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
      rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
      rfl
    · rfl
  exact Finite.of_injective emb hinj

private lemma stepAux_stk_len_le (tm : FinTM2) (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (k : tm.K) :
    ((TM2.stepAux stmt v S).stk k).length ≤ (S k).length + stmtPushes2 stmt := by
  induction stmt generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h1; omega
    · simp only [Function.update_of_ne hk] at h1; omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]; exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes2]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1; exact h1
  | load _ q ih => simp only [TM2.stepAux, stmtPushes2]; exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes2]
    cases p v
    · simp only [Bool.cond_false]; have := ih₂ v S; omega
    · simp only [Bool.cond_true]; have := ih₁ v S; omega
  | goto _ => simp [TM2.stepAux, stmtPushes2]
  | halt => simp [TM2.stepAux, stmtPushes2]

private lemma poly_le_polyBound (P : Polynomial ℕ) :
    ∃ B k : ℕ, ∀ m : ℕ, P.eval m ≤ polyBound B k m := by
  refine ⟨∑ i ∈ P.support, P.coeff i, P.natDegree, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum, polyBound, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
  have hpow : m ^ i ≤ (m + 1) ^ P.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos m) hle)
  exact Nat.mul_le_mul_left _ hpow

theorem FP_of_finTM2PolyFun {f : List Bool → List Bool} (hf : FinTM2PolyFun f) : FP f := by
  classical
  obtain ⟨M₂, hΓ⟩ := hf
  let tm := M₂.tm
  have : Fintype tm.K := tm.kFin
  have : Fintype tm.Λ := tm.ΛFin
  have : Fintype tm.σ := tm.σFin
  have : ∀ k, Fintype (tm.Γ k) := fun k => Fintype.ofFinite (tm.Γ k)
  let Kcard := Fintype.card tm.K
  let eK : tm.K ≃ Fin Kcard := Fintype.equivFin tm.K
  let tapeOf : tm.K → Fin (Kcard + 1) := fun k => (eK k).succ
  have htapeOf_ne0 : ∀ k, tapeOf k ≠ 0 := fun k => Fin.succ_ne_zero _
  have htapeOf_inj : Function.Injective tapeOf := fun _ _ h => eK.injective (Fin.succ_inj.mp h)
  let S : ℕ := (Finset.univ : Finset tm.K).sup (fun k => Fintype.card (tm.Γ k))
  let eΓ : ∀ k, tm.Γ k ≃ Fin (Fintype.card (tm.Γ k)) := fun k => Fintype.equivFin (tm.Γ k)
  let symCode : ∀ k, tm.Γ k → Fin (S + 3) := fun k a =>
    ⟨3 + (eΓ k a).val, by
      have h1 : (eΓ k a).val < Fintype.card (tm.Γ k) := (eΓ k a).isLt
      have h2 : Fintype.card (tm.Γ k) ≤ S :=
        Finset.le_sup (f := fun k => Fintype.card (tm.Γ k)) (Finset.mem_univ k)
      omega⟩
  let decodeSym : ∀ k, Fin (S + 3) → Option (tm.Γ k) := fun k c =>
    if h : 3 ≤ c.val ∧ c.val - 3 < Fintype.card (tm.Γ k) then
      some ((eΓ k).symm ⟨c.val - 3, h.2⟩)
    else none
  have hdec0 : ∀ k, decodeSym k 0 = none := fun k => by
    simp [decodeSym]
  have hdecCode : ∀ k a, decodeSym k (symCode k a) = some a := fun k a => by
    have hlt : (eΓ k a).val < Fintype.card (tm.Γ k) := (eΓ k a).isLt
    simp only [decodeSym, symCode]
    have hcond : 3 ≤ 3 + (eΓ k a).val ∧ (3 + (eΓ k a).val) - 3 < Fintype.card (tm.Γ k) := by omega
    rw [dif_pos hcond]
    congr 1
    have : (⟨(3 + (eΓ k a).val) - 3, hcond.2⟩ : Fin (Fintype.card (tm.Γ k))) = eΓ k a := by
      ext; simp
    rw [this, Equiv.symm_apply_apply]
  let allStmts : List (TM2.Stmt tm.Γ tm.Λ tm.σ) :=
    (Finset.univ : Finset tm.Λ).toList.flatMap (fun l => stmtList (tm.m l))
  have hmem_m : ∀ l : tm.Λ, tm.m l ∈ allStmts := fun l => by
    simp only [allStmts, List.mem_flatMap]
    exact ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), self_mem_stmtList _⟩
  have hmem_sub : ∀ {s₁ s₂ : TM2.Stmt tm.Γ tm.Λ tm.σ},
      s₂ ∈ allStmts → s₁ ∈ stmtList s₂ → s₁ ∈ allStmts := by
    intro s₁ s₂ hs2 hs1
    simp only [allStmts, List.mem_flatMap] at hs2 ⊢
    obtain ⟨l, hl, hml⟩ := hs2
    exact ⟨l, hl, stmtList_sub hml s₁ hs1⟩
  have : Finite (SimQ tm allStmts) := simQ_finite tm allStmts hΓ
  have : Fintype (SimQ tm allStmts) := Fintype.ofFinite _
  have hQpos : 0 < Fintype.card (SimQ tm allStmts) :=
    Fintype.card_pos_iff.mpr ⟨SimQ.initScanRight⟩
  let Qpred := Fintype.card (SimQ tm allStmts) - 1
  have hQcard : Fintype.card (SimQ tm allStmts) = Qpred + 1 := by omega
  let eQ0 : SimQ tm allStmts ≃ Fin (Qpred + 1) :=
    (Fintype.equivFin (SimQ tm allStmts)).trans (finCongr hQcard)
  let eQ : SimQ tm allStmts ≃ Fin (Qpred + 1) :=
    eQ0.trans (Equiv.swap (eQ0 SimQ.initScanRight) 0)
  have heQ_init : eQ SimQ.initScanRight = 0 := by
    simp [eQ]
  let transQ : SimQ tm allStmts → (Fin (Kcard + 1) → Fin (S + 3)) →
      Action (SimQ tm allStmts) (Fin (S + 3)) (Fin (Kcard + 1)) := fun q syms =>
    match q with
    | .initScanRight =>
      if syms 0 = 0 then
        .step .initCopyLeft syms (fun i => if i = 0 then .left else .stay) none
      else
        .step .initScanRight syms (fun i => if i = 0 then .right else .stay) none
    | .initCopyLeft =>
      if syms 0 = 0 then
        .step (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) syms (fun _ => .stay) none
      else
        .step (.initPushSym (decide (syms 0 = 2))) syms
          (fun i => if i = 0 then .left else if i = tapeOf tm.k₀ then .right else .stay) none
    | .initPushSym b =>
      .step .initCopyLeft
        (fun i => if i = tapeOf tm.k₀ then symCode tm.k₀ (M₂.inputAlphabet.invFun b) else syms i)
        (fun _ => .stay) none
    | .run ⟨stmt, hst⟩ s =>
      match stmt, hst with
      | .push k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.pushWrite k (f s) ⟨q', hq'⟩ s) syms
          (fun i => if i = tapeOf k then .right else .stay) none
      | .pop k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        match decodeSym k (syms (tapeOf k)) with
        | none =>
          .step (.run ⟨q', hq'⟩ (f s none)) syms (fun _ => .stay) none
        | some a =>
          .step (.run ⟨q', hq'⟩ (f s (some a)))
            (fun i => if i = tapeOf k then 0 else syms i)
            (fun i => if i = tapeOf k then .left else .stay) none
      | .peek k f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run ⟨q', hq'⟩ (f s (decodeSym k (syms (tapeOf k))))) syms (fun _ => .stay) none
      | .load f q', hst' =>
        have hq' : q' ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run ⟨q', hq'⟩ (f s)) syms (fun _ => .stay) none
      | .branch p q₁ q₂, hst' =>
        have hq₁ : q₁ ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        have hq₂ : q₂ ∈ allStmts :=
          hmem_sub hst' (by simp [stmtList, self_mem_stmtList])
        .step (.run (if p s then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) s) syms (fun _ => .stay) none
      | .goto f, _ =>
        .step (.run ⟨tm.m (f s), hmem_m (f s)⟩ s) syms (fun _ => .stay) none
      | .halt, _ =>
        .step .emitOut syms (fun _ => .stay) none
    | .pushWrite k a next s =>
      .step (.run next s)
        (fun i => if i = tapeOf k then symCode k a else syms i)
        (fun _ => .stay) none
    | .emitOut =>
      match decodeSym tm.k₁ (syms (tapeOf tm.k₁)) with
      | none => .halt
      | some a =>
        .step .emitOut
          (fun i => if i = tapeOf tm.k₁ then 0 else syms i)
          (fun i => if i = tapeOf tm.k₁ then .left else .stay)
          (some (M₂.outputAlphabet a))
  let M : TM := {
    states := Qpred
    symbols := S
    tapes := Kcard
    table := fun q syms _ =>
      match transQ (eQ.symm q) syms with
      | .halt => .halt
      | .step next wr mv out => .step (eQ next) wr mv out
  }
  -- Stack tape invariant
  let StackTape : ∀ k, List (tm.Γ k) → ℤ → (ℤ → Fin (S + 3)) → Prop := fun k stk hd cell =>
    hd = (stk.length : ℤ) ∧
    (∀ p : ℤ, p ≤ 0 → cell p = 0) ∧
    (∀ p : ℤ, (stk.length : ℤ) < p → cell p = 0) ∧
    (∀ (j : ℕ) (hj : j < stk.length), cell ((stk.length - j : ℕ) : ℤ) = symCode k stk[j])
  let AllStacks : (∀ k, List (tm.Γ k)) → Config M → Prop := fun stks cfg =>
    ∀ k, StackTape k (stks k) (cfg.head (tapeOf k)) (cfg.cells (tapeOf k))
  -- Helper: top symbol read from StackTape
  have hTop : ∀ k stk hd cell, StackTape k stk hd cell →
      decodeSym k (cell hd) = stk.head? := by
    intro k stk hd cell hst
    rcases hst with ⟨rfl, hle0, _, hget⟩
    cases stk with
    | nil =>
      simp only [List.length_nil, Nat.cast_zero, List.head?_nil]
      rw [hle0 0 le_rfl, hdec0]
    | cons a rest =>
      have h0 := hget 0 (by simp)
      simp only [Nat.sub_zero, List.getElem_cons_zero, List.head?_cons] at h0 ⊢
      rw [h0, hdecCode]
  -- Helper: pop updates StackTape
  have hPopTape : ∀ k a rest hd cell, StackTape k (a :: rest) hd cell →
      StackTape k rest (hd - 1) (fun p => if p = hd then 0 else cell p) := by
    intro k a rest hd cell ⟨hhd, hle0, hgt, hget⟩
    subst hhd
    dsimp only [StackTape]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp
      have hne : p ≠ ((a :: rest).length : ℤ) := by simp; omega
      rw [if_neg hne]; exact hle0 p hp
    · intro p hp
      by_cases heq : p = ((a :: rest).length : ℤ)
      · rw [if_pos heq]
      · rw [if_neg heq]; apply hgt; simp at heq ⊢; omega
    · intro j hj
      have hne : ((rest.length - j : ℕ) : ℤ) ≠ ((a :: rest).length : ℤ) := by simp; omega
      rw [if_neg hne]
      have h1 := hget (j + 1) (by simp; omega)
      have hsub : (a :: rest).length - (j + 1) = rest.length - j := by simp
      rw [hsub] at h1
      simpa using h1
  -- Helper: push updates StackTape
  have hPushTape : ∀ k a stk hd cell, StackTape k stk hd cell →
      StackTape k (a :: stk) (hd + 1) (fun p => if p = hd + 1 then symCode k a else cell p) := by
    intro k a stk hd cell ⟨hhd, hle0, hgt, hget⟩
    subst hhd
    dsimp only [StackTape]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp
      have hne : p ≠ (stk.length : ℤ) + 1 := by omega
      rw [if_neg hne]; exact hle0 p hp
    · intro p hp
      have hne : p ≠ (stk.length : ℤ) + 1 := by simp at hp; omega
      rw [if_neg hne]; exact hgt p (by simp at hp; omega)
    · intro j hj
      cases j with
      | zero =>
        have heq : (((a :: stk).length - 0 : ℕ) : ℤ) = (stk.length : ℤ) + 1 := by simp
        rw [heq, if_pos rfl]; rfl
      | succ j' =>
        have hsub : (a :: stk).length - (j' + 1) = stk.length - j' := by simp
        have hne : ((stk.length - j' : ℕ) : ℤ) ≠ (stk.length : ℤ) + 1 := by omega
        rw [hsub, if_neg hne]
        exact hget j' (by simp at hj; omega)
  -- Helper: single step of M from state qQ
  have hStepM : ∀ (t : ℕ) (qQ : SimQ tm allStmts) (cfg : Config M),
      cfg.q = eQ qQ →
      match transQ qQ (fun i => cfg.cells i (cfg.head i)) with
      | .halt => sim M (t + 1) (fun _ => false) cfg = some cfg.revOutput.reverse
      | .step next wr mv out =>
        sim M (t + 1) (fun _ => false) cfg = sim M t (fun _ => false) {
          q := eQ next
          head := fun i => match mv i with
            | .left => cfg.head i - 1
            | .stay => cfg.head i
            | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then wr i else cfg.cells i j
          revOutput := out.toList ++ cfg.revOutput } := by
    intro t qQ cfg hq
    have htab : M.table cfg.q (fun i => cfg.cells i (cfg.head i)) false =
        match transQ qQ (fun i => cfg.cells i (cfg.head i)) with
        | .halt => .halt
        | .step next wr mv out => .step (eQ next) wr mv out := by
      simp only [M, hq, Equiv.symm_apply_apply]
    cases htr : transQ qQ (fun i => cfg.cells i (cfg.head i)) with
    | halt => simp only [sim, htab, htr]
    | step next wr mv out => simp only [sim, htab, htr]; rfl
  -- Phase 1: Emit output from StackTape k₁
  have hEmit : ∀ (stk1 : List (tm.Γ tm.k₁)) (cfg : Config M) (t : ℕ),
      cfg.q = eQ .emitOut →
      StackTape tm.k₁ stk1 (cfg.head (tapeOf tm.k₁)) (cfg.cells (tapeOf tm.k₁)) →
      stk1.length + 1 ≤ t →
      sim M t (fun _ => false) cfg =
        some (cfg.revOutput.reverse ++ stk1.map M₂.outputAlphabet) := by
    intro stk1
    induction stk1 with
    | nil =>
      intro cfg t hq hst ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
      have htop := hTop tm.k₁ [] _ _ hst
      have hstep := hStepM t' .emitOut cfg hq
      simp only [transQ, htop] at hstep
      simpa using hstep
    | cons a rest ih =>
      intro cfg t hq hst ht
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by simp at ht; omega)
      have htop := hTop tm.k₁ (a :: rest) _ _ hst
      have hstep := hStepM t' .emitOut cfg hq
      simp only [transQ, htop] at hstep
      let cfg' : Config M := {
        q := eQ .emitOut
        head := fun i => match (if i = tapeOf tm.k₁ then Move.left else Move.stay) with
          | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
        cells := fun i j => if j = cfg.head i then
          (if i = tapeOf tm.k₁ then 0 else cfg.cells i (cfg.head i)) else cfg.cells i j
        revOutput := (some (M₂.outputAlphabet a)).toList ++ cfg.revOutput }
      rw [hstep]
      have hst' : StackTape tm.k₁ rest (cfg'.head (tapeOf tm.k₁)) (cfg'.cells (tapeOf tm.k₁)) := by
        simpa [cfg'] using hPopTape tm.k₁ a rest _ _ hst
      have hrec := ih cfg' t' rfl hst' (by simp at ht; omega)
      simpa [cfg', List.reverse_cons, List.append_assoc] using hrec
  -- Helper: identity cell update lemma
  have hCellId : ∀ (cfg : Config M) (i : Fin (Kcard + 1)),
      (fun j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j) = cfg.cells i := by
    intro cfg i; funext j; by_cases h : j = cfg.head i <;> simp [h]
  -- Phase 2: Execute a single `TM2.Stmt` (matching `TM2.stepAux`)
  have hExecStmt : ∀ (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ) (hst : stmt ∈ allStmts)
      (s : tm.σ) (stks : ∀ k, List (tm.Γ k)) (cfg : Config M),
      cfg.q = eQ (.run ⟨stmt, hst⟩ s) →
      AllStacks stks cfg →
      cfg.revOutput = [] →
      ∃ d ≤ stmtCost stmt, ∃ cfg' : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) cfg = sim M (t - d) (fun _ => false) cfg') ∧
        AllStacks (TM2.stepAux stmt s stks).stk cfg' ∧
        cfg'.revOutput = [] ∧
        match (TM2.stepAux stmt s stks).l with
        | none => cfg'.q = eQ .emitOut
        | some l' => cfg'.q = eQ (.run ⟨tm.m l', hmem_m l'⟩ (TM2.stepAux stmt s stks).var) := by
    intro stmt
    induction stmt with
    | halt =>
      intro hst s stks cfg hq hS hout
      let cfg' : Config M := {
        q := eQ .emitOut
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      refine ⟨1, by simp [stmtCost], cfg', fun t ht => ?_, ?_, hout, rfl⟩
      · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' (.run ⟨.halt, hst⟩ s) cfg hq
        simp only [transQ, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      · intro k; simpa [TM2.stepAux, cfg', hCellId] using hS k
    | goto f =>
      intro hst s stks cfg hq hS hout
      let cfg' : Config M := {
        q := eQ (.run ⟨tm.m (f s), hmem_m (f s)⟩ s)
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      refine ⟨1, by simp [stmtCost], cfg', fun t ht => ?_, ?_, hout, rfl⟩
      · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' (.run ⟨.goto f, hst⟩ s) cfg hq
        simp only [transQ, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      · intro k; simpa [TM2.stepAux, cfg', hCellId] using hS k
    | load f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      let cfg1 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ (f s))
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih hq' (f s) stks cfg1 rfl hS1 hout
      refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      have hstep := hStepM t' (.run ⟨.load f q', hst⟩ s) cfg hq
      simp only [transQ, Option.toList_none, List.nil_append] at hstep
      rw [hstep, hsim' t' (by omega)]
      congr 1; omega
    | branch p q₁ q₂ ih₁ ih₂ =>
      intro hst s stks cfg hq hS hout
      have hq₁ : q₁ ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have hq₂ : q₂ ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      cases hp : p s with
      | true =>
        let cfg1 : Config M := {
          q := eQ (.run ⟨q₁, hq₁⟩ s)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih₁ hq₁ s stks cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hp] using hS', hout', by simpa [TM2.stepAux, hp] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.branch p q₁ q₂, hst⟩ s) cfg hq
        simp only [transQ, hp, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
      | false =>
        let cfg1 : Config M := {
          q := eQ (.run ⟨q₂, hq₂⟩ s)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks stks cfg1 := fun k => by simpa [cfg1, hCellId] using hS k
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih₂ hq₂ s stks cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hp] using hS', hout', by simpa [TM2.stepAux, hp] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.branch p q₁ q₂, hst⟩ s) cfg hq
        simp only [transQ, hp, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    | peek k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have htop := hTop k (stks k) _ _ (hS k)
      let cfg1 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ (f s (stks k).head?))
        head := cfg.head
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      have hS1 : AllStacks stks cfg1 := fun k' => by simpa [cfg1, hCellId] using hS k'
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ := ih hq' (f s (stks k).head?) stks cfg1 rfl hS1 hout
      refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      have hstep := hStepM t' (.run ⟨.peek k f q', hst⟩ s) cfg hq
      simp only [transQ, htop, Option.toList_none, List.nil_append] at hstep
      rw [hstep, hsim' t' (by omega)]
      congr 1; omega
    | pop k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      have htop := hTop k (stks k) _ _ (hS k)
      cases hstk : stks k with
      | nil =>
        have htop' : decodeSym k (cfg.cells (tapeOf k) (cfg.head (tapeOf k))) = none := by
          rw [htop, hstk]; rfl
        let cfg1 : Config M := {
          q := eQ (.run ⟨q', hq'⟩ (f s none))
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hstksEq : Function.update stks k (stks k).tail = stks := by
          funext k'; by_cases hk : k' = k
          · subst hk; simp [hstk]
          · simp [hk]
        have hS1 : AllStacks (Function.update stks k (stks k).tail) cfg1 := by
          rw [hstksEq]; intro k'; simpa [cfg1, hCellId] using hS k'
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
          ih hq' (f s none) (Function.update stks k (stks k).tail) cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hstk] using hS', hout', by simpa [TM2.stepAux, hstk] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.pop k f q', hst⟩ s) cfg hq
        simp only [transQ, htop', Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
      | cons a rest =>
        have htop' : decodeSym k (cfg.cells (tapeOf k) (cfg.head (tapeOf k))) = some a := by
          rw [htop, hstk]; rfl
        let cfg1 : Config M := {
          q := eQ (.run ⟨q', hq'⟩ (f s (some a)))
          head := fun i => match (if i = tapeOf k then Move.left else Move.stay) with
            | .left => cfg.head i - 1
            | .stay => cfg.head i
            | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then
            (if i = tapeOf k then 0 else cfg.cells i (cfg.head i)) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hS1 : AllStacks (Function.update stks k (stks k).tail) cfg1 := by
          intro k'
          by_cases hk : k' = k
          · subst k'
            simp only [Function.update_self, hstk, List.tail_cons, cfg1, ↓reduceIte]
            exact hPopTape k a rest _ _ (hstk ▸ hS k)
          · have hne : tapeOf k' ≠ tapeOf k := fun h => hk (htapeOf_inj h)
            simp only [Function.update_of_ne hk, cfg1, if_neg hne]
            simpa [hCellId] using hS k'
        obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
          ih hq' (f s (some a)) (Function.update stks k (stks k).tail) cfg1 rfl hS1 hout
        refine ⟨1 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_,
          by simpa [TM2.stepAux, hstk] using hS', hout', by simpa [TM2.stepAux, hstk] using hq''⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' (.run ⟨.pop k f q', hst⟩ s) cfg hq
        simp only [transQ, htop', Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    | push k f q' ih =>
      intro hst s stks cfg hq hS hout
      have hq' : q' ∈ allStmts := hmem_sub hst (by simp [stmtList, self_mem_stmtList])
      let cfg1 : Config M := {
        q := eQ (.pushWrite k (f s) ⟨q', hq'⟩ s)
        head := fun i => match (if i = tapeOf k then Move.right else Move.stay) with
          | .left => cfg.head i - 1
          | .stay => cfg.head i
          | .right => cfg.head i + 1
        cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
        revOutput := cfg.revOutput }
      let cfg2 : Config M := {
        q := eQ (.run ⟨q', hq'⟩ s)
        head := cfg1.head
        cells := fun i j => if j = cfg1.head i then
          (if i = tapeOf k then symCode k (f s) else cfg1.cells i (cfg1.head i)) else cfg1.cells i j
        revOutput := cfg.revOutput }
      have hS2 : AllStacks (Function.update stks k (f s :: stks k)) cfg2 := by
        intro k'
        by_cases hk : k' = k
        · subst k'
          have hcelleq : cfg1.cells (tapeOf k) = cfg.cells (tapeOf k) := hCellId cfg (tapeOf k)
          have hhdeq : cfg1.head (tapeOf k) = cfg.head (tapeOf k) + 1 := by simp [cfg1]
          simp only [Function.update_self, cfg2, ↓reduceIte, hcelleq, hhdeq]
          exact hPushTape k (f s) (stks k) _ _ (hS k)
        · have hne : tapeOf k' ≠ tapeOf k := fun h => hk (htapeOf_inj h)
          have hcelleq : cfg1.cells (tapeOf k') = cfg.cells (tapeOf k') := hCellId cfg (tapeOf k')
          have hhdeq : cfg1.head (tapeOf k') = cfg.head (tapeOf k') := by simp [cfg1, if_neg hne]
          simp only [Function.update_of_ne hk, cfg2, if_neg hne, hcelleq, hhdeq]
          simpa [hCellId] using hS k'
      obtain ⟨d', hd', cfg', hsim', hS', hout', hq''⟩ :=
        ih hq' s (Function.update stks k (f s :: stks k)) cfg2 rfl hS2 hout
      refine ⟨2 + d', by simp [stmtCost]; omega, cfg', fun t ht => ?_, hS', hout', hq''⟩
      obtain ⟨t1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
      obtain ⟨t2, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t1 by omega)
      have hstep1 := hStepM (t2 + 1) (.run ⟨.push k f q', hst⟩ s) cfg hq
      simp only [transQ, Option.toList_none, List.nil_append] at hstep1
      have hstep2 := hStepM t2 (.pushWrite k (f s) ⟨q', hq'⟩ s) cfg1 rfl
      simp only [transQ, Option.toList_none, List.nil_append] at hstep2
      rw [hstep1, hstep2, hsim' t2 (by omega)]
      congr 1; omega
  -- Phase 3: Execute `nSteps` of `tm.step`
  let maxCost : ℕ := (Finset.univ : Finset tm.Λ).sup (fun l => stmtCost (tm.m l))
  let maxPush : ℕ := (Finset.univ : Finset tm.Λ).sup (fun l => stmtPushes2 (tm.m l))
  have hRunSteps : ∀ (nSteps : ℕ) (c c' : tm.Cfg) (cfg : Config M),
      (flip bind tm.step)^[nSteps] (some c) = some c' →
      AllStacks c.stk cfg →
      cfg.revOutput = [] →
      (match c.l with
        | none => cfg.q = eQ .emitOut
        | some l => cfg.q = eQ (.run ⟨tm.m l, hmem_m l⟩ c.var)) →
      ∃ d ≤ nSteps * maxCost, ∃ cfg' : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) cfg = sim M (t - d) (fun _ => false) cfg') ∧
        AllStacks c'.stk cfg' ∧
        cfg'.revOutput = [] ∧
        (match c'.l with
          | none => cfg'.q = eQ .emitOut
          | some l => cfg'.q = eQ (.run ⟨tm.m l, hmem_m l⟩ c'.var)) ∧
        (c'.stk tm.k₁).length ≤ (c.stk tm.k₁).length + nSteps * maxPush := by
    intro nSteps
    induction nSteps with
    | zero =>
      intro c c' cfg hev hS hout hq
      simp only [Function.iterate_zero_apply, Option.some.injEq] at hev
      subst hev
      exact ⟨0, by simp, cfg, fun t _ => by simp, hS, hout, hq, by simp⟩
    | succ ns ih =>
      intro c c' cfg hev hS hout hq
      rw [Function.iterate_succ_apply] at hev
      rcases c with ⟨l_opt, v, stks⟩
      cases l_opt with
      | none =>
        have hnone : (flip bind tm.step) (some ⟨none, v, stks⟩) = none := rfl
        rw [hnone] at hev
        have hnone2 : ∀ m, (flip bind tm.step)^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        rw [hnone2] at hev; cases hev
      | some l =>
        have hsome : (flip bind tm.step) (some ⟨some l, v, stks⟩) = some (TM2.stepAux (tm.m l) v stks) := rfl
        rw [hsome] at hev
        dsimp only at hq
        obtain ⟨d1, hd1, cfg1, hsim1, hS1, hout1, hq1⟩ := hExecStmt (tm.m l) (hmem_m l) v stks cfg hq hS hout
        obtain ⟨d2, hd2, cfg', hsim2, hS', hout', hq', hlen'⟩ := ih (TM2.stepAux (tm.m l) v stks) c' cfg1 hev hS1 hout1 hq1
        have hcost : stmtCost (tm.m l) ≤ maxCost :=
          Finset.le_sup (f := fun l => stmtCost (tm.m l)) (Finset.mem_univ l)
        have hpush : stmtPushes2 (tm.m l) ≤ maxPush :=
          Finset.le_sup (f := fun l => stmtPushes2 (tm.m l)) (Finset.mem_univ l)
        have hlen1 := stepAux_stk_len_le tm (tm.m l) v stks tm.k₁
        refine ⟨d1 + d2, by rw [Nat.succ_mul]; omega, cfg', fun t ht => ?_, hS', hout', hq', ?_⟩
        · rw [hsim1 t (by omega), hsim2 (t - d1) (by omega)]
          congr 1; omega
        · dsimp only; rw [Nat.succ_mul]; omega
  -- Phase 0: Initialization from `initial M w` to `initList tm (w.map M₂.inputAlphabet.invFun)`
  have hInitPhase : ∀ (w : List Bool),
      ∃ d ≤ 3 * w.length + 2, ∃ cfg : Config M,
        (∀ t, d ≤ t → sim M t (fun _ => false) (initial M w) = sim M (t - d) (fun _ => false) cfg) ∧
        AllStacks (initList tm (w.map M₂.inputAlphabet.invFun)).stk cfg ∧
        cfg.revOutput = [] ∧
        cfg.q = eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) := by
    intro w
    let initT0 : ℤ → Fin (S + 3) := (initial M w).cells 0
    have hT0_eq : ∀ p : ℤ, initT0 p = if 0 ≤ p then
        match w[p.toNat]? with | none => 0 | some false => 1 | some true => 2 else 0 := by
      intro p
      by_cases hp : 0 ≤ p
      · simp only [initT0, initial, ge_iff_le, hp, and_self, ↓reduceIte]
        cases w[p.toNat]? <;> rfl
      · simp [initT0, initial, hp]
    -- Phase 0a: scan right from pos `j` to `w.length`
    have hScan : ∀ (rem : ℕ) (cfg : Config M),
        rem ≤ w.length →
        cfg.q = eQ .initScanRight →
        cfg.head 0 = (w.length - rem : ℕ) →
        cfg.cells 0 = initT0 →
        AllStacks (fun _ => []) cfg →
        cfg.revOutput = [] →
        ∃ cfg' : Config M,
          (∀ t, rem + 1 ≤ t → sim M t (fun _ => false) cfg = sim M (t - (rem + 1)) (fun _ => false) cfg') ∧
          cfg'.q = eQ .initCopyLeft ∧
          cfg'.head 0 = (w.length : ℤ) - 1 ∧
          cfg'.cells 0 = initT0 ∧
          AllStacks (fun _ => []) cfg' ∧
          cfg'.revOutput = [] := by
      intro rem
      induction rem with
      | zero =>
        intro cfg _ hq hhd h0 hS hout
        have hzero : cfg.cells 0 (cfg.head 0) = 0 := by
          rw [h0, hhd, hT0_eq]
          simp
        let cfg' : Config M := {
          q := eQ .initCopyLeft
          head := fun i => match (if i = 0 then Move.left else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        refine ⟨cfg', fun t ht => ?_, rfl, by simp [cfg', hhd], by rw [show cfg'.cells 0 = cfg.cells 0 from hCellId cfg 0, h0],
          fun k => by simp only [cfg', if_neg (htapeOf_ne0 k), hCellId]; exact hS k, hout⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
        have hstep := hStepM t' .initScanRight cfg hq
        simp only [transQ, hzero, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        simpa [cfg'] using hstep
      | succ rem ih =>
        intro cfg hle hq hhd h0 hS hout
        have hlt : w.length - (rem + 1) < w.length := by omega
        have hne0 : cfg.cells 0 (cfg.head 0) ≠ 0 := by
          rw [h0, hhd, hT0_eq]
          simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, List.getElem?_eq_getElem hlt]
          cases w[w.length - (rem + 1)]
          · simp
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < S + 3 by omega)]
        let cfg1 : Config M := {
          q := eQ .initScanRight
          head := fun i => match (if i = 0 then Move.right else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        have hhd1 : cfg1.head 0 = (w.length - rem : ℕ) := by
          simp only [cfg1, ↓reduceIte, hhd]; omega
        obtain ⟨cfg', hsim', hq', hhd', h0', hS', hout'⟩ :=
          ih cfg1 (by omega) rfl hhd1 (by rw [show cfg1.cells 0 = cfg.cells 0 from hCellId cfg 0, h0])
            (fun k => by simp only [cfg1, if_neg (htapeOf_ne0 k), hCellId]; exact hS k) hout
        refine ⟨cfg', fun t ht => ?_, hq', hhd', h0', hS', hout'⟩
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        have hstep := hStepM t' .initScanRight cfg hq
        simp only [transQ, hne0, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
        rw [hstep, hsim' t' (by omega)]
        congr 1; omega
    -- Phase 0b: copy left from `(m : ℤ) - 1` down to `-1`, building stack `w.drop m` on `tapeOf tm.k₀`
    have hCopy : ∀ (m : ℕ) (cfg : Config M),
        m ≤ w.length →
        cfg.q = eQ .initCopyLeft →
        cfg.head 0 = (m : ℤ) - 1 →
        cfg.cells 0 = initT0 →
        AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop m).map M₂.inputAlphabet.invFun)) cfg →
        cfg.revOutput = [] →
        ∃ cfg' : Config M,
          (∀ t, 2 * m + 1 ≤ t → sim M t (fun _ => false) cfg = sim M (t - (2 * m + 1)) (fun _ => false) cfg') ∧
          cfg'.q = eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState) ∧
          AllStacks (Function.update (fun _ => []) tm.k₀ (w.map M₂.inputAlphabet.invFun)) cfg' ∧
          cfg'.revOutput = [] := by
      intro m
      induction m with
      | zero =>
        intro cfg _ hq hhd h0 hS hout
        have hzero : cfg.cells 0 (cfg.head 0) = 0 := by
          rw [h0, hhd, hT0_eq]; simp
        let cfg' : Config M := {
          q := eQ (.run ⟨tm.m tm.main, hmem_m tm.main⟩ tm.initialState)
          head := cfg.head
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        refine ⟨cfg', fun t ht => ?_, rfl, ?_, hout⟩
        · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
          have hstep := hStepM t' .initCopyLeft cfg hq
          simp only [transQ, hzero, ↓reduceIte, Option.toList_none, List.nil_append] at hstep
          simpa [cfg'] using hstep
        · intro k
          simpa [cfg', hCellId] using hS k
      | succ m ih =>
        intro cfg hle hq hhd h0 hS hout
        have hm : m < w.length := by omega
        have hcell : cfg.cells 0 (cfg.head 0) = if w[m] then 2 else 1 := by
          rw [h0, hhd, hT0_eq]
          have hge : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
          have hto : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by omega
          rw [if_pos hge, hto, List.getElem?_eq_getElem hm]
          cases w[m] <;> rfl
        have hne0 : cfg.cells 0 (cfg.head 0) ≠ 0 := by
          rw [hcell]; cases w[m]
          · simp
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
        have hbit : decide (cfg.cells 0 (cfg.head 0) = 2) = w[m] := by
          rw [hcell]; cases w[m]
          · simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.symbols + 3 by omega)]
          · simp
        let cfg1 : Config M := {
          q := eQ (.initPushSym w[m])
          head := fun i => match (if i = 0 then Move.left else if i = tapeOf tm.k₀ then Move.right else Move.stay) with
            | .left => cfg.head i - 1 | .stay => cfg.head i | .right => cfg.head i + 1
          cells := fun i j => if j = cfg.head i then cfg.cells i (cfg.head i) else cfg.cells i j
          revOutput := cfg.revOutput }
        let cfg2 : Config M := {
          q := eQ .initCopyLeft
          head := cfg1.head
          cells := fun i j => if j = cfg1.head i then
            (if i = tapeOf tm.k₀ then symCode tm.k₀ (M₂.inputAlphabet.invFun w[m])
              else cfg1.cells i (cfg1.head i)) else cfg1.cells i j
          revOutput := cfg.revOutput }
        have hhd2 : cfg2.head 0 = (m : ℤ) - 1 := by
          simp only [cfg2, cfg1, ↓reduceIte, hhd]; omega
        have h02 : cfg2.cells 0 = initT0 := by
          have hne : (0 : Fin (Kcard + 1)) ≠ tapeOf tm.k₀ := (htapeOf_ne0 tm.k₀).symm
          have h1 : cfg1.cells 0 = initT0 := by rw [show cfg1.cells 0 = cfg.cells 0 from hCellId cfg 0, h0]
          change (fun j => if j = cfg1.head 0 then (if (0 : Fin (Kcard + 1)) = tapeOf tm.k₀ then _ else cfg1.cells 0 (cfg1.head 0)) else cfg1.cells 0 j) = initT0
          simp only [if_neg hne, h1]
          funext j; by_cases h : j = cfg1.head 0 <;> simp [h]
        have hdrop : w.drop m = w[m] :: w.drop (m + 1) := List.drop_eq_getElem_cons hm
        have hS2 : AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop m).map M₂.inputAlphabet.invFun)) cfg2 := by
          intro k
          by_cases hk : k = tm.k₀
          · subst hk
            have hcelleq : cfg1.cells (tapeOf tm.k₀) = cfg.cells (tapeOf tm.k₀) := hCellId cfg (tapeOf tm.k₀)
            have hhdeq : cfg1.head (tapeOf tm.k₀) = cfg.head (tapeOf tm.k₀) + 1 := by
              simp [cfg1, if_neg (htapeOf_ne0 tm.k₀)]
            simp only [Function.update_self, hdrop, List.map_cons, cfg2, ↓reduceIte, hcelleq, hhdeq]
            exact hPushTape tm.k₀ (M₂.inputAlphabet.invFun w[m]) _ _ _ (by simpa using hS tm.k₀)
          · have hne : tapeOf k ≠ tapeOf tm.k₀ := fun h => hk (htapeOf_inj h)
            have hcelleq : cfg1.cells (tapeOf k) = cfg.cells (tapeOf k) := hCellId cfg (tapeOf k)
            have hhdeq : cfg1.head (tapeOf k) = cfg.head (tapeOf k) := by
              simp [cfg1, if_neg (htapeOf_ne0 k), if_neg hne]
            simp only [Function.update_of_ne hk, cfg2, if_neg hne, hcelleq, hhdeq]
            simpa [hCellId, Function.update_of_ne hk] using hS k
        obtain ⟨cfg', hsim', hq', hS', hout'⟩ := ih cfg2 (by omega) rfl hhd2 h02 hS2 hout
        refine ⟨cfg', fun t ht => ?_, hq', hS', hout'⟩
        obtain ⟨t1, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
        obtain ⟨t2, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t1 by omega)
        have hstep1 := hStepM (t2 + 1) .initCopyLeft cfg hq
        simp only [transQ, hne0, ↓reduceIte, hbit, Option.toList_none, List.nil_append] at hstep1
        have hstep2 := hStepM t2 (.initPushSym w[m]) cfg1 rfl
        simp only [transQ, Option.toList_none, List.nil_append] at hstep2
        rw [hstep1, hstep2, hsim' t2 (by omega)]
        congr 1; omega
    have hInitStacks : AllStacks (fun _ => []) (initial M w) := by
      intro k
      refine ⟨rfl, fun p _ => by simp [initial, htapeOf_ne0 k],
        fun p _ => by simp [initial, htapeOf_ne0 k], fun j hj => by simp at hj⟩
    obtain ⟨cfg1, hsim1, hq1, hhd1, h01, hS1, hout1⟩ :=
      hScan w.length (initial M w) le_rfl heQ_init.symm (by simp [initial]) rfl hInitStacks rfl
    have hS1' : AllStacks (Function.update (fun _ => []) tm.k₀ ((w.drop w.length).map M₂.inputAlphabet.invFun)) cfg1 := by
      intro k; by_cases hk : k = tm.k₀
      · subst hk; simp [Function.update_self]; exact hS1 tm.k₀
      · simp [Function.update_of_ne hk]; exact hS1 k
    obtain ⟨cfg2, hsim2, hq2, hS2, hout2⟩ := hCopy w.length cfg1 le_rfl hq1 hhd1 h01 hS1' hout1
    have hInitEq : (initList tm (w.map M₂.inputAlphabet.invFun)).stk =
        Function.update (fun _ => []) tm.k₀ (w.map M₂.inputAlphabet.invFun) := by
      funext k
      by_cases hk : k = tm.k₀
      · subst hk; simp [initList]
      · simp [initList, hk]
    refine ⟨(w.length + 1) + (2 * w.length + 1), by omega, cfg2, fun t ht => ?_,
      by rw [hInitEq]; exact hS2, hout2, hq2⟩
    rw [hsim1 t (by omega), hsim2 (t - (w.length + 1)) (by omega)]
    congr 1; omega
  -- Combine all phases and bound total time by `polyBound B k w.length`
  let Ptime : Polynomial ℕ :=
    Polynomial.C (maxCost + maxPush) * M₂.time + Polynomial.C 4 * Polynomial.X + Polynomial.C 10
  obtain ⟨B, k, hBk⟩ := poly_le_polyBound Ptime
  refine ⟨M, B, k, fun w => ?_⟩
  obtain ⟨⟨nSteps, hev⟩, hnle⟩ := M₂.outputsFun w
  change (flip bind tm.step)^[nSteps] (some (initList tm (w.map M₂.inputAlphabet.invFun))) =
    some (haltList tm ((f w).map M₂.outputAlphabet.invFun)) at hev
  obtain ⟨d0, hd0, cfg0, hsim0, hS0, hout0, hq0⟩ := hInitPhase w
  obtain ⟨d1, hd1, cfg1, hsim1, hS1, hout1, hq1, hlen1⟩ :=
    hRunSteps nSteps _ _ cfg0 hev hS0 hout0 hq0
  have hInitK1Len : ((initList tm (w.map M₂.inputAlphabet.invFun)).stk tm.k₁).length ≤ w.length := by
    by_cases hk : tm.k₁ = tm.k₀
    · rw [hk]; simp [initList]
    · simp [initList, hk]
  have hOutLen : ((f w).map M₂.outputAlphabet.invFun).length ≤ w.length + nSteps * maxPush := by
    have h1 : (haltList tm ((f w).map M₂.outputAlphabet.invFun)).stk tm.k₁ =
        (f w).map M₂.outputAlphabet.invFun := by simp [haltList]
    rw [← h1]
    exact hlen1.trans (Nat.add_le_add_right hInitK1Len _)
  have hTotal : d0 + d1 + (((f w).map M₂.outputAlphabet.invFun).length + 1) ≤
      polyBound B k w.length := by
    have h1 : d0 + d1 + (((f w).map M₂.outputAlphabet.invFun).length + 1) ≤
        (maxCost + maxPush) * M₂.time.eval w.length + 4 * w.length + 10 := by
      have hmul : nSteps * maxCost + nSteps * maxPush ≤ (maxCost + maxPush) * M₂.time.eval w.length := by
        calc nSteps * maxCost + nSteps * maxPush
            = (maxCost + maxPush) * nSteps := by ring
          _ ≤ (maxCost + maxPush) * M₂.time.eval w.length := Nat.mul_le_mul_left _ hnle
      omega
    have h2 : (maxCost + maxPush) * M₂.time.eval w.length + 4 * w.length + 10 =
        Ptime.eval w.length := by
      simp [Ptime]
    exact (h1.trans_eq h2).trans (hBk w.length)
  unfold det
  rw [hsim0 _ (by omega), hsim1 _ (by omega)]
  have hq1' : cfg1.q = eQ .emitOut := by simpa [haltList] using hq1
  have hSk1 : StackTape tm.k₁ ((f w).map M₂.outputAlphabet.invFun)
      (cfg1.head (tapeOf tm.k₁)) (cfg1.cells (tapeOf tm.k₁)) := by
    simpa [haltList] using hS1 tm.k₁
  rw [hEmit _ cfg1 _ hq1' hSk1 (by omega), hout1]
  simp [List.map_map, Function.comp_def]

theorem FP_of_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTime f) : FP f :=
  FP_of_finTM2PolyFun (finTM2PolyFun_of_isPolyTime hf)

end OMA.TwoHalfH2.FPBridge


/-! ## Part 2: Degree-2 Linearization, Feasibility Ball, and Fixed-Point Khachiyan Ellipsoid Method -/

namespace OMA.TwoHalfH2.Math

open Finset Matrix
open scoped BigOperators

open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### 2A. Degree-2 Feature Map `phi` and Linearization of `Q L i` -/

/-- Dimension of the degree-2 monomial feature space on `{0, 1}^n`:
index `0` is constant `1`, indices `1 .. n` are `x_a`, and indices `1 + n + a * n + b` are `x_a * x_b`. -/
def featDim (n : ℕ) : ℕ := 1 + n + n * n

lemma featDim_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ featDim n := by
  unfold featDim; nlinarith

lemma featDim_le_three_sq {n : ℕ} (hn : 1 ≤ n) : featDim n ≤ 3 * n * n := by
  unfold featDim; nlinarith

def phiVec (n : ℕ) (x : Cube n) : Fin (featDim n) → ℤ := fun idx =>
  if h0 : idx.val = 0 then 1
  else if h1 : idx.val < 1 + n then
    if x ⟨idx.val - 1, by omega⟩ then 1 else 0
  else
    let t := idx.val - (1 + n)
    let a := t / n
    let b := t % n
    if ha : a < n then
      if hb : b < n then
        if x ⟨a, ha⟩ && x ⟨b, hb⟩ then 1 else 0
      else 0
    else 0

lemma phiVec_zero_or_one {n : ℕ} (x : Cube n) (k : Fin (featDim n)) :
    phiVec n x k = 0 ∨ phiVec n x k = 1 := by
  unfold phiVec
  dsimp only
  split_ifs <;> simp

lemma phiVec_abs_le_one {n : ℕ} (x : Cube n) (k : Fin (featDim n)) :
    |phiVec n x k| ≤ 1 := by
  rcases phiVec_zero_or_one x k with h | h <;> simp [h]

lemma phiVec_zero {n : ℕ} (x : Cube n) :
    phiVec n x ⟨0, by unfold featDim; omega⟩ = 1 := by
  simp [phiVec]

lemma phiVec_lin {n : ℕ} (x : Cube n) (a : Fin n) :
    phiVec n x ⟨1 + a.val, by unfold featDim; have := a.isLt; omega⟩ = if x a then 1 else 0 := by
  unfold phiVec
  have h0 : ¬ (1 + a.val = 0) := by omega
  have h1 : 1 + a.val < 1 + n := by have := a.isLt; omega
  simp only [h0, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

lemma phiVec_quad {n : ℕ} (x : Cube n) (a b : Fin n) :
    phiVec n x ⟨1 + n + a.val * n + b.val, by
      unfold featDim
      have ha := a.isLt
      have hb := b.isLt
      have hmul : (a.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
      rw [Nat.succ_mul] at hmul; omega⟩ =
      (if x a then (1 : ℤ) else 0) * (if x b then 1 else 0) := by
  unfold phiVec
  have ha := a.isLt
  have hb := b.isLt
  have hn : 0 < n := by omega
  have h0 : ¬ (1 + n + a.val * n + b.val = 0) := by omega
  have h1 : ¬ (1 + n + a.val * n + b.val < 1 + n) := by omega
  have ht : 1 + n + a.val * n + b.val - (1 + n) = a.val * n + b.val := by omega
  have hdiv : (a.val * n + b.val) / n = a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
  have hmod : (a.val * n + b.val) % n = b.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  simp only [h0, h1, ↓reduceDIte, ht, hdiv, hmod, ha, hb, Fin.eta]
  cases x a <;> cases x b <;> rfl

lemma single_prod_eq_dot_phiVec {n : ℕ} (p₁ p₂ : (Fin n → ℤ) × ℤ) :
    ∃ c : Fin (featDim n) → ℤ, ∀ x : Cube n,
      (2 * ((∑ j, if x j then p₁.1 j else 0) - p₁.2) + 1) *
        (2 * ((∑ j, if x j then p₂.1 j else 0) - p₂.2) + 1) =
        ∑ k : Fin (featDim n), c k * phiVec n x k := by
  let a₁ : ℤ := 1 - 2 * p₁.2
  let a₂ : ℤ := 1 - 2 * p₂.2
  let c : Fin (featDim n) → ℤ := fun idx =>
    if h0 : idx.val = 0 then a₁ * a₂
    else if h1 : idx.val < 1 + n then
      let j : Fin n := ⟨idx.val - 1, by omega⟩
      2 * a₂ * p₁.1 j + 2 * a₁ * p₂.1 j
    else
      let t := idx.val - (1 + n)
      let i := t / n
      let j := t % n
      if hi : i < n then
        if hj : j < n then 4 * p₁.1 ⟨i, hi⟩ * p₂.1 ⟨j, hj⟩ else 0
      else 0
  refine ⟨c, fun x => ?_⟩
  let s₁ : ℤ := ∑ j : Fin n, if x j then p₁.1 j else 0
  let s₂ : ℤ := ∑ j : Fin n, if x j then p₂.1 j else 0
  have hL : (2 * (s₁ - p₁.2) + 1) * (2 * (s₂ - p₂.2) + 1) =
      a₁ * a₂ + (2 * a₂ * s₁ + 2 * a₁ * s₂) + 4 * (s₁ * s₂) := by
    dsimp only [a₁, a₂]; ring
  have hs₁ : s₁ = ∑ j : Fin n, p₁.1 j * (if x j then 1 else 0) := by
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  have hs₂ : s₂ = ∑ j : Fin n, p₂.1 j * (if x j then 1 else 0) := by
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
  -- Split `Fin (featDim n)` into `{0} ∪ [1, 1+n) ∪ [1+n, 1+n+n*n)`
  let eSplit : Unit ⊕ Fin n ⊕ (Fin n × Fin n) ≃ Fin (featDim n) :=
    { toFun := fun s => match s with
        | Sum.inl () => ⟨0, by unfold featDim; omega⟩
        | Sum.inr (Sum.inl j) => ⟨1 + j.val, by unfold featDim; have := j.isLt; omega⟩
        | Sum.inr (Sum.inr ⟨i, j⟩) => ⟨1 + n + i.val * n + j.val, by
            unfold featDim
            have hi := i.isLt; have hj := j.isLt
            have hmul : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
            rw [Nat.succ_mul] at hmul; omega⟩
      invFun := fun idx =>
        if h0 : idx.val = 0 then Sum.inl ()
        else if h1 : idx.val < 1 + n then Sum.inr (Sum.inl ⟨idx.val - 1, by omega⟩)
        else
          have hn : 0 < n := by
            by_contra h0'
            have hn0 : n = 0 := by omega
            have hlt := idx.isLt
            unfold featDim at hlt
            have hnn : n * n = 0 := by rw [hn0]
            omega
          have hlt2 : idx.val - (1 + n) < n * n := by
            have hlt := idx.isLt; unfold featDim at hlt; omega
          let t := idx.val - (1 + n)
          Sum.inr (Sum.inr (⟨t / n, Nat.div_lt_of_lt_mul hlt2⟩, ⟨t % n, Nat.mod_lt t hn⟩))
      left_inv := fun s => by
        rcases s with ⟨⟩ | j | ⟨i, j⟩
        · simp
        · have h1 : 1 + j.val < 1 + n := by have := j.isLt; omega
          simp [h1]
        · have hi := i.isLt; have hj := j.isLt; have hn : 0 < n := by omega
          have h0 : ¬ (1 + n + i.val * n + j.val = 0) := by omega
          have h1 : ¬ (1 + n + i.val * n + j.val < 1 + n) := by omega
          have ht : 1 + n + i.val * n + j.val - (1 + n) = i.val * n + j.val := by omega
          have hd : (i.val * n + j.val) / n = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
          have hm : (i.val * n + j.val) % n = j.val := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          simp only [h0, h1, ↓reduceDIte, ht, hd, hm, Fin.eta]
      right_inv := fun idx => by
        by_cases h0 : idx.val = 0
        · apply Fin.ext; simp [h0]
        · by_cases h1 : idx.val < 1 + n
          · apply Fin.ext; simp only [h0, h1, ↓reduceDIte]; omega
          · have hn : 0 < n := by
              by_contra hn0; have hn' : n = 0 := by omega
              have hlt := idx.isLt; unfold featDim at hlt
              have hnn : n * n = 0 := by rw [hn']
              omega
            apply Fin.ext
            simp only [h0, h1, ↓reduceDIte]
            have hdm := Nat.div_add_mod (idx.val - (1 + n)) n
            rw [mul_comm] at hdm; omega }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h0_term : ∑ u : Unit, c (eSplit (Sum.inl u)) * phiVec n x (eSplit (Sum.inl u)) = a₁ * a₂ := by
    rw [Fintype.sum_unique]; simp [eSplit, c, phiVec]
  have h1_term : ∑ j : Fin n, c (eSplit (Sum.inr (Sum.inl j))) * phiVec n x (eSplit (Sum.inr (Sum.inl j))) =
      2 * a₂ * s₁ + 2 * a₁ * s₂ := by
    rw [hs₁, hs₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h1 : 1 + j.val < 1 + n := by have := j.isLt; omega
    have hc : c (eSplit (Sum.inr (Sum.inl j))) = 2 * a₂ * p₁.1 j + 2 * a₁ * p₂.1 j := by
      simp [eSplit, c, h1]
    have hp : phiVec n x (eSplit (Sum.inr (Sum.inl j))) = if x j then 1 else 0 := phiVec_lin x j
    rw [hc, hp]; ring
  have h2_term : ∑ i : Fin n, ∑ j : Fin n,
      c (eSplit (Sum.inr (Sum.inr (i, j)))) * phiVec n x (eSplit (Sum.inr (Sum.inr (i, j)))) =
      4 * (s₁ * s₂) := by
    rw [hs₁, hs₂, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hi := i.isLt; have hj := j.isLt; have hn : 0 < n := by omega
    have h1 : ¬ (1 + n + i.val * n + j.val < 1 + n) := by omega
    have ht : 1 + n + i.val * n + j.val - (1 + n) = i.val * n + j.val := by omega
    have hd : (i.val * n + j.val) / n = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
    have hm : (i.val * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have hc : c (eSplit (Sum.inr (Sum.inr (i, j)))) = 4 * p₁.1 i * p₂.1 j := by
      simp [eSplit, c, h1, ht, hd, hm, hi, hj]
    have hp : phiVec n x (eSplit (Sum.inr (Sum.inr (i, j)))) =
        (if x i then (1 : ℤ) else 0) * (if x j then 1 else 0) := phiVec_quad x i j
    rw [hc, hp]; ring
  rw [h0_term, h1_term, h2_term, hL]; ring

lemma Q_eq_dot_phiVec {n : ℕ} (L : List (((Fin n → ℤ) × ℤ) × ((Fin n → ℤ) × ℤ))) :
    ∃ c : Fin (featDim n) → ℤ, ∀ x : Cube n,
      (L.map fun q =>
        (2 * ((∑ j, if x j then q.1.1 j else 0) - q.1.2) + 1) *
        (2 * ((∑ j, if x j then q.2.1 j else 0) - q.2.2) + 1)).sum =
        ∑ k : Fin (featDim n), c k * phiVec n x k := by
  induction L with
  | nil =>
    exact ⟨fun _ => 0, fun _ => by simp⟩
  | cons q rest ih =>
    obtain ⟨cq, hq⟩ := single_prod_eq_dot_phiVec q.1 q.2
    obtain ⟨cr, hr⟩ := ih
    refine ⟨fun k => cq k + cr k, fun x => ?_⟩
    rw [List.map_cons, List.sum_cons, hq x, hr x]
    simp only [add_mul, Finset.sum_add_distrib]

/-! ### 2B. Feasibility Radius & Margin via Minimum-Norm Point and Gram Matrix Cramer Bound -/

private lemma det_abs_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (B : ℝ)
    (_hB : 0 ≤ B) (hM : ∀ i j, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial m : ℝ) * B ^ m := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), B ^ m := by
        apply Finset.sum_le_sum
        intro σ _
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        calc ∏ i : Fin m, |M (σ i) i| ≤ ∏ _i : Fin m, B :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)
          _ = B ^ m := by simp
    _ = (Nat.factorial m : ℝ) * B ^ m := by
        simp [Fintype.card_perm]

/-- If a finite set `V ⊆ {-1, 0, 1}^D` admits a strict linear separator `c₀ ∈ ℝ^D`, then there exists
`c* ∈ ℝ^D` with `|c* k| ≤ D^(2*D + 2)` and `⟨c*, v⟩ ≥ 1` for every `v ∈ V`. -/
theorem exists_bounded_unit_separator {D : ℕ} (hD : 3 ≤ D)
    (V : Finset (Fin D → ℤ)) (hV : ∀ v ∈ V, ∀ k, |v k| ≤ 1)
    (hFeas : ∃ c₀ : Fin D → ℝ, ∀ v ∈ V, 0 < ∑ k : Fin D, c₀ k * (v k : ℝ)) :
    ∃ c : Fin D → ℝ, (∀ k, |c k| ≤ (D : ℝ) ^ (2 * D + 2)) ∧
      (∀ v ∈ V, 1 ≤ ∑ k : Fin D, c k * (v k : ℝ)) := by
  classical
  by_cases hVempty : V = ∅
  · subst hVempty
    refine ⟨0, fun k => ?_, fun _ h => by simp at h⟩
    simp only [Pi.zero_apply, abs_zero]
    positivity
  -- Scale `c₀` so that `∀ v ∈ V, 1 ≤ ⟨c₁, v⟩`
  obtain ⟨c₀, hc₀⟩ := hFeas
  have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVempty
  obtain ⟨vMin, hvMin, hMin⟩ := V.exists_min_image (fun v => ∑ k : Fin D, c₀ k * (v k : ℝ)) hVne
  set μ : ℝ := ∑ k : Fin D, c₀ k * (vMin k : ℝ)
  have hμ : 0 < μ := hc₀ vMin hvMin
  let c₁ : Fin D → ℝ := fun k => c₀ k / μ
  have hc₁ : ∀ v ∈ V, 1 ≤ ∑ k : Fin D, c₁ k * (v k : ℝ) := by
    intro v hv
    have hsum : ∑ k : Fin D, c₁ k * (v k : ℝ) = (∑ k : Fin D, c₀ k * (v k : ℝ)) / μ := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; dsimp only [c₁]; ring
    rw [hsum, one_le_div hμ]
    exact hMin v hv
  -- Minimize `∑ k, (c k)^2` on the compact nonempty set `K := {c | (∀ v ∈ V, 1 ≤ ⟨c, v⟩) ∧ (∀ k, |c k| ≤ M₁)}`
  let R1 : ℝ := ∑ k : Fin D, (c₁ k) ^ 2
  have hR1 : 0 ≤ R1 := Finset.sum_nonneg fun k _ => sq_nonneg _
  let K : Set (Fin D → ℝ) :=
    {c | (∀ v ∈ V, 1 ≤ ∑ k : Fin D, c k * (v k : ℝ)) ∧ ∑ k : Fin D, (c k) ^ 2 ≤ R1}
  have hc₁K : c₁ ∈ K := ⟨hc₁, le_rfl⟩
  have hKclosed : IsClosed K := by
    have h1 : IsClosed {c : Fin D → ℝ | ∀ v ∈ V, 1 ≤ ∑ k : Fin D, c k * (v k : ℝ)} := by
      have : {c : Fin D → ℝ | ∀ v ∈ V, 1 ≤ ∑ k : Fin D, c k * (v k : ℝ)} =
          ⋂ v ∈ V, {c : Fin D → ℝ | 1 ≤ ∑ k : Fin D, c k * (v k : ℝ)} := by ext c; simp
      rw [this]
      exact isClosed_biInter fun v _ =>
        isClosed_le continuous_const (continuous_finsetSum _ fun k _ =>
          (continuous_apply k).mul continuous_const)
    have h2 : IsClosed {c : Fin D → ℝ | ∑ k : Fin D, (c k) ^ 2 ≤ R1} :=
      isClosed_le (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2) continuous_const
    exact h1.inter h2
  have hKcompact : IsCompact K := by
    have hsub : K ⊆ Set.pi Set.univ (fun _ : Fin D => Set.Icc (-Real.sqrt R1) (Real.sqrt R1)) := by
      intro c hc k _
      have hsq : (c k) ^ 2 ≤ R1 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ k)) hc.2
      have habs : |c k| ≤ Real.sqrt R1 := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      exact abs_le.mp habs
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hKclosed hsub
  have hCont : Continuous (fun c : Fin D → ℝ => ∑ k : Fin D, (c k) ^ 2) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2
  obtain ⟨c, hcK, hcMin⟩ := hKcompact.exists_isMinOn ⟨c₁, hc₁K⟩ hCont.continuousOn
  -- `c` minimizes `∑ k, (c k)^2` over ALL `P := {y | ∀ v ∈ V, 1 ≤ ⟨y, v⟩}`
  have hcMinAll : ∀ y : Fin D → ℝ, (∀ v ∈ V, 1 ≤ ∑ k : Fin D, y k * (v k : ℝ)) →
      ∑ k : Fin D, (c k) ^ 2 ≤ ∑ k : Fin D, (y k) ^ 2 := by
    intro y hy
    by_cases hle : ∑ k : Fin D, (y k) ^ 2 ≤ R1
    · exact hcMin ⟨hy, hle⟩
    · exact le_trans hcK.2 (le_of_not_ge hle)
  -- Active constraints `A`
  let A : Finset (Fin D → ℤ) := V.filter (fun v => ∑ k : Fin D, c k * (v k : ℝ) = 1)
  let emb : (Fin D → ℤ) → (Fin D → ℝ) := fun v k => (v k : ℝ)
  let S : Submodule ℝ (Fin D → ℝ) := Submodule.span ℝ (emb '' (A : Set (Fin D → ℤ)))
  -- Prove `c ∈ S` by orthogonal projection in EuclideanSpace
  have hcMemS : c ∈ S := by
    let toE : (Fin D → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin D) := (EuclideanSpace.equiv (Fin D) ℝ).symm
    let SE : Submodule ℝ (EuclideanSpace ℝ (Fin D)) := S.map toE.toLinearMap
    have : CompleteSpace SE := FiniteDimensional.complete ℝ SE
    let cE : EuclideanSpace ℝ (Fin D) := toE c
    have hmemSup : cE ∈ SE ⊔ SEᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rcases Submodule.mem_sup.mp hmemSup with ⟨cProj, hcProjSE, cPerp, hcPerpOrth, hsumE⟩
    let d : Fin D → ℝ := toE.symm cPerp
    have hdOrth : ∀ v ∈ A, ∑ k : Fin D, d k * (v k : ℝ) = 0 := by
      intro v hv
      have hvSE : toE (emb v) ∈ SE := Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)
      have horth := Submodule.inner_right_of_mem_orthogonal hvSE hcPerpOrth
      have hinner : @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (toE (emb v)) cPerp =
          ∑ k : Fin D, d k * (v k : ℝ) := by
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl; intro k _
        simp [d, toE, emb, mul_comm]
      linarith
    have hdInnerC : ∑ k : Fin D, c k * d k = ∑ k : Fin D, (d k) ^ 2 := by
      have h1 : @inner ℝ (EuclideanSpace ℝ (Fin D)) _ cProj cPerp = 0 :=
        Submodule.inner_right_of_mem_orthogonal hcProjSE hcPerpOrth
      have h2 : @inner ℝ (EuclideanSpace ℝ (Fin D)) _ cE cPerp =
          @inner ℝ (EuclideanSpace ℝ (Fin D)) _ cPerp cPerp := by
        rw [← hsumE, inner_add_left, h1, zero_add]
      have hL : @inner ℝ (EuclideanSpace ℝ (Fin D)) _ cE cPerp = ∑ k : Fin D, c k * d k := by
        rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro k _; simp [cE, d, toE, mul_comm]
      have hR : @inner ℝ (EuclideanSpace ℝ (Fin D)) _ cPerp cPerp = ∑ k : Fin D, (d k) ^ 2 := by
        rw [PiLp.inner_apply]; apply Finset.sum_congr rfl; intro k _; simp [d, toE, sq]
      linarith
    by_cases hd0 : d = 0
    · have hcp0 : cPerp = 0 := by
        have := congrArg toE hd0; simpa [d] using this
      have hcEq : cE = cProj := by rw [← hsumE, hcp0, add_zero]
      have hcSE : cE ∈ SE := hcEq ▸ hcProjSE
      rcases Submodule.mem_map.mp hcSE with ⟨u, huS, huEq⟩
      have : u = c := toE.injective huEq
      rwa [← this]
    · -- Contradiction: `c - t • d` stays feasible for small `t > 0` and has strictly smaller squared norm
      have hdSqPos : 0 < ∑ k : Fin D, (d k) ^ 2 := by
        obtain ⟨k₀, hk₀⟩ : ∃ k, d k ≠ 0 := Function.ne_iff.mp hd0
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
          (Finset.single_le_sum (fun k _ => sq_nonneg (d k)) (Finset.mem_univ k₀))
      -- Choose `t ∈ (0, 1)` small enough so inactive constraints remain `≥ 1`
      let inactive := V.filter (fun v => ∑ k : Fin D, c k * (v k : ℝ) ≠ 1)
      have hExistsT : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
          ∀ v ∈ inactive, 1 ≤ ∑ k : Fin D, (c k - t * d k) * (v k : ℝ) := by
        by_cases hi : inactive = ∅
        · exact ⟨1 / 2, by norm_num, by norm_num, fun _ h => by simp [hi] at h⟩
        · have hine : inactive.Nonempty := Finset.nonempty_iff_ne_empty.mpr hi
          obtain ⟨v₀, hv₀, hminI⟩ := inactive.exists_min_image (fun v => ∑ k : Fin D, c k * (v k : ℝ) - 1) hine
          set gap : ℝ := ∑ k : Fin D, c k * (v₀ k : ℝ) - 1
          have hgap : 0 < gap := by
            have hv0V : v₀ ∈ V := (Finset.mem_filter.mp hv₀).1
            have hv0ne : ∑ k : Fin D, c k * (v₀ k : ℝ) ≠ 1 := (Finset.mem_filter.mp hv₀).2
            have hv0ge := hcK.1 v₀ hv0V
            dsimp only [gap]; linarith [lt_of_le_of_ne hv0ge hv0ne.symm]
          set Mdot : ℝ := ∑ k : Fin D, |d k| + 1
          have hMdot : 0 < Mdot := by
            have : 0 ≤ ∑ k : Fin D, |d k| := Finset.sum_nonneg fun k _ => abs_nonneg _
            dsimp only [Mdot]; linarith
          refine ⟨min (1 / 2) (gap / Mdot), lt_min (by norm_num) (div_pos hgap hMdot),
            lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun v hv => ?_⟩
          have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
          have hdotLe : |∑ k : Fin D, d k * (v k : ℝ)| ≤ Mdot := by
            calc |∑ k : Fin D, d k * (v k : ℝ)|
                ≤ ∑ k : Fin D, |d k * (v k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin D, |d k| := by
                  apply Finset.sum_le_sum; intro k _
                  rw [abs_mul]
                  have hv1 : |(v k : ℝ)| ≤ 1 := by exact_mod_cast hV v hvV k
                  nlinarith [abs_nonneg (d k)]
              _ ≤ Mdot := by dsimp only [Mdot]; linarith
          have hsplit : ∑ k : Fin D, (c k - min (1 / 2) (gap / Mdot) * d k) * (v k : ℝ) =
              (∑ k : Fin D, c k * (v k : ℝ)) - min (1 / 2) (gap / Mdot) * (∑ k : Fin D, d k * (v k : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
          rw [hsplit]
          have hminV : gap ≤ ∑ k : Fin D, c k * (v k : ℝ) - 1 := hminI v hv
          have htPos : 0 < min (1 / 2) (gap / Mdot) := lt_min (by norm_num) (div_pos hgap hMdot)
          have htLe : min (1 / 2) (gap / Mdot) ≤ gap / Mdot := min_le_right _ _
          have hmul : min (1 / 2) (gap / Mdot) * (∑ k : Fin D, d k * (v k : ℝ)) ≤ gap := by
            calc min (1 / 2) (gap / Mdot) * (∑ k : Fin D, d k * (v k : ℝ))
                ≤ min (1 / 2) (gap / Mdot) * Mdot :=
                  mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hdotLe) (le_of_lt htPos)
              _ ≤ (gap / Mdot) * Mdot := mul_le_mul_of_nonneg_right htLe (le_of_lt hMdot)
              _ = gap := div_mul_cancel₀ gap (ne_of_gt hMdot)
          linarith
      obtain ⟨t, ht0, ht1, htInact⟩ := hExistsT
      let y : Fin D → ℝ := fun k => c k - t * d k
      have hyFeas : ∀ v ∈ V, 1 ≤ ∑ k : Fin D, y k * (v k : ℝ) := by
        intro v hv
        by_cases hact : ∑ k : Fin D, c k * (v k : ℝ) = 1
        · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨hv, hact⟩
          have hsplit : ∑ k : Fin D, y k * (v k : ℝ) =
              (∑ k : Fin D, c k * (v k : ℝ)) - t * (∑ k : Fin D, d k * (v k : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; dsimp only [y]; ring
          rw [hsplit, hact, hdOrth v hvA]; ring_nf; exact le_rfl
        · exact htInact v (Finset.mem_filter.mpr ⟨hv, hact⟩)
      have hnorm : ∑ k : Fin D, (y k) ^ 2 =
          (∑ k : Fin D, (c k) ^ 2) - (2 * t - t ^ 2) * (∑ k : Fin D, (d k) ^ 2) := by
        have h1 : ∑ k : Fin D, (y k) ^ 2 =
            (∑ k : Fin D, (c k) ^ 2) - 2 * t * (∑ k : Fin D, c k * d k) + t ^ 2 * (∑ k : Fin D, (d k) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro k _; dsimp only [y]; ring
        rw [h1, hdInnerC]; ring
      have hmin := hcMinAll y hyFeas
      have hpos : 0 < 2 * t - t ^ 2 := by nlinarith
      nlinarith
  -- Extract a linearly independent subset `B ⊆ emb '' A` spanning `S`
  obtain ⟨Bset, hBsub, hBspan, hBind⟩ := exists_linearIndependent ℝ (emb '' (A : Set (Fin D → ℤ)))
  have hBfin : Bset.Finite := ((A.finite_toSet).image emb).subset hBsub
  let : Fintype Bset := hBfin.fintype
  let m : ℕ := Fintype.card Bset
  let eB : Bset ≃ Fin m := Fintype.equivFin Bset
  let bVec : Fin m → (Fin D → ℝ) := fun i => (eB.symm i).val
  have hmLeD : m ≤ D := by
    have hli : LinearIndependent ℝ bVec := hBind.comp eB.symm eB.symm.injective
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    exact hcard
  -- Recover integer vectors for each `bVec i`
  have hbA : ∀ i : Fin m, ∃ v ∈ A, emb v = bVec i := fun i => hBsub (eB.symm i).property
  choose bInt hbIntA hbIntEq using hbA
  -- Write `c = ∑ i, lam i • bVec i`
  have hcSpanB : c ∈ Submodule.span ℝ (Set.range bVec) := by
    have hrange : Set.range bVec = Bset := by
      ext u; simp only [Set.mem_range, bVec]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eB.symm i).property, fun hu => ⟨eB ⟨u, hu⟩, by simp⟩⟩
    rw [hrange, hBspan]
    exact hcMemS
  rw [Submodule.mem_span_range_iff_exists_fun] at hcSpanB
  obtain ⟨lam, hlam⟩ := hcSpanB
  -- Form integer Gram matrix `Gint : Matrix (Fin m) (Fin m) ℤ` and its real cast `G`
  let Gint : Matrix (Fin m) (Fin m) ℤ := fun i j => ∑ k : Fin D, bInt i k * bInt j k
  let G : Matrix (Fin m) (Fin m) ℝ := fun i j => (Gint i j : ℝ)
  have hGmul : G *ᵥ lam = fun _ => (1 : ℝ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, G, Gint, Int.cast_sum, Int.cast_mul]
    have h1 : ∑ j : Fin m, (∑ k : Fin D, (bInt i k : ℝ) * (bInt j k : ℝ)) * lam j =
        ∑ k : Fin D, (∑ j : Fin m, lam j * bVec j k) * (bInt i k : ℝ) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      have := congrFun (hbIntEq j) k
      dsimp only [emb] at this
      rw [← this]; ring
    rw [h1]
    have h2 : (fun k => ∑ j : Fin m, lam j * bVec j k) = c := by
      funext k
      have := congrFun hlam k
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simp_rw [show ∀ k, (∑ j : Fin m, lam j * bVec j k) = c k from fun k => congrFun h2 k]
    exact (Finset.mem_filter.mp (hbIntA i)).2
  -- Show `G.det ≠ 0` using linear independence of `bVec`
  have hGdetNe : G.det ≠ 0 := by
    intro hdet0
    obtain ⟨u, hu0, hGu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hquad : ∑ k : Fin D, (∑ j : Fin m, u j * bVec j k) ^ 2 = 0 := by
      have h0 : u ⬝ᵥ (G *ᵥ u) = 0 := by rw [hGu, dotProduct_zero]
      have hEq : u ⬝ᵥ (G *ᵥ u) = ∑ k : Fin D, (∑ j : Fin m, u j * bVec j k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, G, Gint, Int.cast_sum, Int.cast_mul]
        have hstep : ∀ k : Fin D, (∑ j : Fin m, u j * bVec j k) ^ 2 =
            ∑ i : Fin m, ∑ j : Fin m, u i * ((bInt i k : ℝ) * (bInt j k : ℝ) * u j) := by
          intro k
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          have hi := congrFun (hbIntEq i) k
          have hj := congrFun (hbIntEq j) k
          dsimp only [emb] at hi hj
          rw [← hi, ← hj]; ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.mul_sum]
      linarith
    have hsum0 : ∑ j : Fin m, u j • bVec j = 0 := by
      funext k
      have hk0 : (∑ j : Fin m, u j * bVec j k) ^ 2 = 0 :=
        le_antisymm (hquad ▸ Finset.single_le_sum (f := fun t => (∑ j : Fin m, u j * bVec j t) ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sq_eq_zero_iff.mp hk0
    have hli : LinearIndependent ℝ bVec := hBind.comp eB.symm eB.symm.injective
    have huAll0 := Fintype.linearIndependent_iff.mp hli u hsum0
    exact hu0 (funext huAll0)
  -- Since `G` is an integer matrix with `det G ≠ 0`, `1 ≤ |G.det|`
  have hGdetGe1 : 1 ≤ |G.det| := by
    have hcast : G.det = (Gint.det : ℝ) := by
      have hmap : G = (Int.castRingHom ℝ).mapMatrix Gint := by ext i j; rfl
      rw [hmap, ← RingHom.map_det]; rfl
    rw [hcast]
    have hneInt : Gint.det ≠ 0 := by
      intro h0; apply hGdetNe; rw [hcast, h0, Int.cast_zero]
    have hge1 : (1 : ℤ) ≤ |Gint.det| := Int.one_le_abs hneInt
    exact_mod_cast hge1
  -- Cramer's rule: `lam = G.det⁻¹ • (G.adjugate *ᵥ (fun _ => 1))`
  have hCramer : ∀ i : Fin m, G.det * lam i = ∑ j : Fin m, G.adjugate i j := by
    intro i
    have h1 := congrFun (congrArg (fun M => M *ᵥ lam) (Matrix.adjugate_mul G)) i
    rw [← Matrix.mulVec_mulVec, hGmul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    simpa [Matrix.mulVec, dotProduct] using h1.symm
  -- Bound every entry of `G` by `D` and every entry of `G.adjugate` by `D^(2*D)`
  have hGentry : ∀ i j : Fin m, |G i j| ≤ (D : ℝ) := by
    intro i j
    simp only [G, Gint, Int.cast_sum, Int.cast_mul]
    calc |∑ k : Fin D, (bInt i k : ℝ) * (bInt j k : ℝ)|
        ≤ ∑ k : Fin D, |(bInt i k : ℝ) * (bInt j k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin D, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro k _
          rw [abs_mul]
          have hi : |(bInt i k : ℝ)| ≤ 1 := by exact_mod_cast hV (bInt i) (Finset.mem_filter.mp (hbIntA i)).1 k
          have hj : |(bInt j k : ℝ)| ≤ 1 := by exact_mod_cast hV (bInt j) (Finset.mem_filter.mp (hbIntA j)).1 k
          nlinarith [abs_nonneg (bInt i k : ℝ), abs_nonneg (bInt j k : ℝ)]
      _ = (D : ℝ) := by simp
  have hAdj : ∀ i j : Fin m, |G.adjugate i j| ≤ (D : ℝ) ^ (2 * D) := by
    intro i j
    rw [Matrix.adjugate_apply]
    -- `updateRow G j (Pi.single i 1)` has all entries bounded by `D`
    have hupd : ∀ r s : Fin m, |(G.updateRow j (Pi.single i 1)) r s| ≤ (D : ℝ) := by
      intro r s
      by_cases hr : r = j
      · subst hr
        rw [Matrix.updateRow_self]
        by_cases hs : s = i
        · subst hs; simp only [Pi.single_eq_same, abs_one]; exact_mod_cast (by omega : 1 ≤ D)
        · simp only [Pi.single_eq_of_ne hs, abs_zero]; positivity
      · rw [Matrix.updateRow_ne hr]; exact hGentry r s
    have hdet := det_abs_le_factorial_mul_pow (G.updateRow j (Pi.single i 1)) (D : ℝ) (by positivity) hupd
    have hfac : (Nat.factorial m : ℝ) ≤ (D : ℝ) ^ D := by
      have hf : Nat.factorial m ≤ D ^ D := by
        calc Nat.factorial m ≤ m ^ m := Nat.factorial_le_pow m
          _ ≤ D ^ m := Nat.pow_le_pow_left hmLeD m
          _ ≤ D ^ D := Nat.pow_le_pow_right (by omega) hmLeD
      exact_mod_cast hf
    have hpow : (D : ℝ) ^ m ≤ (D : ℝ) ^ D := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ D) hmLeD
    calc |(G.updateRow j (Pi.single i 1)).det|
        ≤ (Nat.factorial m : ℝ) * (D : ℝ) ^ m := hdet
      _ ≤ (D : ℝ) ^ D * (D : ℝ) ^ D := mul_le_mul hfac hpow (by positivity) (by positivity)
      _ = (D : ℝ) ^ (2 * D) := by rw [← pow_add, two_mul]
  have hLamBound : ∀ i : Fin m, |lam i| ≤ (D : ℝ) ^ (2 * D + 1) := by
    intro i
    have h1 : |G.det| * |lam i| ≤ (D : ℝ) ^ (2 * D + 1) := by
      rw [← abs_mul, hCramer i]
      calc |∑ j : Fin m, G.adjugate i j|
          ≤ ∑ j : Fin m, |G.adjugate i j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (D : ℝ) ^ (2 * D) := Finset.sum_le_sum fun j _ => hAdj i j
        _ = (m : ℝ) * (D : ℝ) ^ (2 * D) := by simp
        _ ≤ (D : ℝ) * (D : ℝ) ^ (2 * D) := mul_le_mul_of_nonneg_right (by exact_mod_cast hmLeD) (by positivity)
        _ = (D : ℝ) ^ (2 * D + 1) := by rw [pow_succ']
    nlinarith [abs_nonneg (lam i)]
  refine ⟨c, fun k => ?_, hcK.1⟩
  have hck : c k = ∑ i : Fin m, lam i * (bInt i k : ℝ) := by
    have := congrFun hlam k
    rw [← this]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    have hi := congrFun (hbIntEq i) k
    dsimp only [emb] at hi; rw [hi]
  rw [hck]
  calc |∑ i : Fin m, lam i * (bInt i k : ℝ)|
      ≤ ∑ i : Fin m, |lam i * (bInt i k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, (D : ℝ) ^ (2 * D + 1) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        have hb1 : |(bInt i k : ℝ)| ≤ 1 := by exact_mod_cast hV (bInt i) (Finset.mem_filter.mp (hbIntA i)).1 k
        have hl := hLamBound i
        nlinarith [abs_nonneg (lam i)]
    _ = (m : ℝ) * (D : ℝ) ^ (2 * D + 1) := by simp
    _ ≤ (D : ℝ) * (D : ℝ) ^ (2 * D + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hmLeD) (by positivity)
    _ = (D : ℝ) ^ (2 * D + 2) := by ring

/-- Full feasibility ball inside the cone: for `D ≥ 3` and `V ⊆ {-1, 0, 1}^D` feasible,
there exists `c*` such that the ball `B(c*, 1/(2*D))` lies inside both the strict cone and `B(0, 2^(3*D^2))`. -/
theorem exists_ball_in_cone {D : ℕ} (hD : 3 ≤ D)
    (V : Finset (Fin D → ℤ)) (hV : ∀ v ∈ V, ∀ k, |v k| ≤ 1)
    (hFeas : ∃ c₀ : Fin D → ℝ, ∀ v ∈ V, 0 < ∑ k : Fin D, c₀ k * (v k : ℝ)) :
    ∃ c : Fin D → ℝ,
      ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - c k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
        (∀ v ∈ V, 0 < ∑ k : Fin D, y k * (v k : ℝ)) ∧
        (∑ k : Fin D, (y k) ^ 2 ≤ ((2 : ℝ) ^ (3 * D * D)) ^ 2) := by
  obtain ⟨c, hcB, hcSep⟩ := exists_bounded_unit_separator hD V hV hFeas
  refine ⟨c, fun y hyBall => ?_⟩
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hdiffCoord : ∀ k : Fin D, |y k - c k| ≤ 1 / (2 * (D : ℝ)) := by
    intro k
    have hsq : (y k - c k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j => (y j - c j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)) hyBall
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  constructor
  · intro v hv
    have hsplit : ∑ k : Fin D, y k * (v k : ℝ) =
        (∑ k : Fin D, c k * (v k : ℝ)) + ∑ k : Fin D, (y k - c k) * (v k : ℝ) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    have herr : |∑ k : Fin D, (y k - c k) * (v k : ℝ)| ≤ 1 / 2 := by
      calc |∑ k : Fin D, (y k - c k) * (v k : ℝ)|
          ≤ ∑ k : Fin D, |(y k - c k) * (v k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin D, (1 / (2 * (D : ℝ))) := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul]
            have hv1 : |(v k : ℝ)| ≤ 1 := by exact_mod_cast hV v hv k
            nlinarith [hdiffCoord k, abs_nonneg (y k - c k)]
        _ = (D : ℝ) * (1 / (2 * (D : ℝ))) := by simp
        _ = 1 / 2 := by field_simp
    have hsep := hcSep v hv
    linarith [neg_abs_le (∑ k : Fin D, (y k - c k) * (v k : ℝ))]
  · have hDle2Dm1 : (D : ℝ) ≤ (2 : ℝ) ^ (D - 1) := by
      have hnat : ∀ k : ℕ, 3 ≤ k → k ≤ 2 ^ (k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk3 : k < 3
          · have : k = 2 := by omega
            subst this; decide
          · have h1 := ih (by omega)
            have h2 : k - 1 + 1 = k := by omega
            calc k + 1 ≤ k + k := by omega
              _ = 2 * k := by ring
              _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 h1
              _ = 2 ^ (k - 1 + 1) := by rw [pow_succ']
              _ = 2 ^ k := by rw [h2]
      exact_mod_cast hnat D hD
    have hDle2D : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := D))
    have hPowBound : (D : ℝ) ^ (2 * D + 2) + 1 ≤ (2 : ℝ) ^ (3 * D * D - D) := by
      have h1 : (D : ℝ) ^ (2 * D + 2) ≤ ((2 : ℝ) ^ (D - 1)) ^ (2 * D + 2) :=
        pow_le_pow_left₀ (by positivity) hDle2Dm1 _
      rw [← pow_mul] at h1
      have hexp : (D - 1) * (2 * D + 2) + 1 ≤ 3 * D * D - D := by
        have hDsq : D * D = (D - 1) * D + D := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        have h1' : (D - 1) * (2 * D + 2) + 1 + D ≤ 3 * D * D := by nlinarith
        omega
      have h2 : (2 : ℝ) ^ ((D - 1) * (2 * D + 2)) + 1 ≤ (2 : ℝ) ^ ((D - 1) * (2 * D + 2) + 1) := by
        rw [pow_succ]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ ((D - 1) * (2 * D + 2)) := one_le_pow₀ (by norm_num)
        linarith
      have h3 : (2 : ℝ) ^ ((D - 1) * (2 * D + 2) + 1) ≤ (2 : ℝ) ^ (3 * D * D - D) :=
        pow_le_pow_right₀ (by norm_num) hexp
      linarith
    have hyCoord : ∀ k : Fin D, |y k| ≤ (2 : ℝ) ^ (3 * D * D - D) := by
      intro k
      have h1 : |y k| ≤ |c k| + |y k - c k| := by
        have := abs_add_le (c k) (y k - c k); simpa using this
      have h2 : 1 / (2 * (D : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith [hcB k, hdiffCoord k]
    calc ∑ k : Fin D, (y k) ^ 2
        ≤ ∑ _k : Fin D, ((2 : ℝ) ^ (3 * D * D - D)) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hyCoord k) 2
      _ = (D : ℝ) * ((2 : ℝ) ^ (3 * D * D - D)) ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ (2 * D) * ((2 : ℝ) ^ (3 * D * D - D)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans hDle2D (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = ((2 : ℝ) ^ (3 * D * D)) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          congr 1
          have hsub : D ≤ 3 * D * D := by nlinarith
          omega

/-! ### 2C. Positive-Definite Loewner Order, Central-Cut Ellipsoid Step, and Perturbation Bounds -/

private lemma posDef_of_dot {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hH : A.IsHermitian) (hpos : ∀ u : Fin D → ℝ, u ≠ 0 → 0 < u ⬝ᵥ (A *ᵥ u)) : A.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, fun u hu => by simpa using hpos u hu⟩

private lemma posDef_dot_pos {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    {u : Fin D → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ (A *ᵥ u) := by
  simpa using hA.dotProduct_mulVec_pos hu

private lemma posDef_dot_nonneg {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (u : Fin D → ℝ) : 0 ≤ u ⬝ᵥ (A *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact le_of_lt (posDef_dot_pos hA hu)

private lemma posDef_scale_one {D : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
  refine posDef_of_dot (by simp [Matrix.IsHermitian]) (fun u hu => ?_)
  have huPos : 0 < u ⬝ᵥ u := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
    exact lt_of_lt_of_le (mul_self_pos.mpr hk₀)
      (Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ k₀))
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hc huPos

private lemma posDef_inv_self {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef) :
    A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  exact ⟨Matrix.mul_nonsing_inv A hunit, Matrix.nonsing_inv_mul A hunit⟩

private lemma posDef_inv_isHerm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hA.isHermitian.eq]

private lemma posDef_inv_posDef {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef) :
    A⁻¹.PosDef := by
  refine posDef_of_dot (posDef_inv_isHerm hA) (fun x hx => ?_)
  have hAx : A⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    have := congrArg (fun v => A *ᵥ v) h0
    rw [Matrix.mulVec_mulVec, (posDef_inv_self hA).1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hx this
  have hpos := posDef_dot_pos hA hAx
  have heq : (A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ x)) = x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, (posDef_inv_self hA).1, Matrix.one_mulVec, dotProduct_comm]
  rwa [heq] at hpos

private lemma posDef_cauchy_schwarz {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    (u v : Fin D → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvv : 0 < v ⬝ᵥ (M *ᵥ v) := posDef_dot_pos hM hv
    let t : ℝ := (u ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (M *ᵥ v))
    have hnonneg : 0 ≤ (u - t • v) ⬝ᵥ (M *ᵥ (u - t • v)) := posDef_dot_nonneg hM (u - t • v)
    have hsymm : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
      have hmt : Mᵀ = M := hM.isHermitian
      rw [hmt]
    have hexp : (u - t • v) ⬝ᵥ (M *ᵥ (u - t • v)) =
        u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsymm]
      simp only [smul_eq_mul]; ring
    rw [hexp] at hnonneg
    have hsimp : u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) =
        u ⬝ᵥ (M *ᵥ u) - (u ⬝ᵥ (M *ᵥ v)) ^ 2 / (v ⬝ᵥ (M *ᵥ v)) := by
      dsimp only [t]; field_simp [ne_of_gt hvv]; ring
    rw [hsimp] at hnonneg
    have hdiv : (u ⬝ᵥ (M *ᵥ v)) ^ 2 / (v ⬝ᵥ (M *ᵥ v)) ≤ u ⬝ᵥ (M *ᵥ u) := by linarith
    exact (div_le_iff₀ hvv).mp hdiv

private lemma posDef_loewner_inv {D : ℕ} {M N : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hle : ∀ u : Fin D → ℝ, u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ (N *ᵥ u)) :
    ∀ u : Fin D → ℝ, u ⬝ᵥ (N⁻¹ *ᵥ u) ≤ u ⬝ᵥ (M⁻¹ *ᵥ u) := by
  intro u
  by_cases hu : u = 0
  · subst hu; simp
  · let z : Fin D → ℝ := N⁻¹ *ᵥ u
    have huzPos : 0 < u ⬝ᵥ z := posDef_dot_pos (posDef_inv_posDef hN) hu
    have hzN : z ⬝ᵥ (N *ᵥ z) = u ⬝ᵥ z := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, (posDef_inv_self hN).1, Matrix.one_mulVec, dotProduct_comm]
    have hzMle : z ⬝ᵥ (M *ᵥ z) ≤ u ⬝ᵥ z := hzN ▸ hle z
    have hcs := posDef_cauchy_schwarz hM (M⁻¹ *ᵥ u) z
    have h1 : (M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ z) = u ⬝ᵥ z := by
      have hmt : Mᵀ = M := hM.isHermitian
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hmt, Matrix.mulVec_mulVec,
        (posDef_inv_self hM).1, Matrix.one_mulVec]
    have h2 : (M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ u)) = u ⬝ᵥ (M⁻¹ *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, (posDef_inv_self hM).1, Matrix.one_mulVec, dotProduct_comm]
    rw [h1, h2] at hcs
    have hprod : (u ⬝ᵥ z) ^ 2 ≤ (u ⬝ᵥ (M⁻¹ *ᵥ u)) * (u ⬝ᵥ z) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hzMle (posDef_dot_nonneg (posDef_inv_posDef hM) u))
    nlinarith

private lemma posDef_det_le_det {D : ℕ} {M N : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) (hN : N.IsHermitian)
    (hle : ∀ u : Fin D → ℝ, u ⬝ᵥ (M *ᵥ u) ≤ u ⬝ᵥ (N *ᵥ u)) :
    M.det ≤ N.det := by
  let hMH := hM.isHermitian
  let U : Matrix (Fin D) (Fin D) ℝ := (hMH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℝ)
  have hU1 : U * Uᵀ = 1 := by
    have := mem_unitaryGroup_iff.mp hMH.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU2 : Uᵀ * U = 1 := by
    have := mem_unitaryGroup_iff'.mp hMH.eigenvectorUnitary.property
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hMspec : M = U * diagonal hMH.eigenvalues * Uᵀ := by
    have hs := hMH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  let Sinv : Matrix (Fin D) (Fin D) ℝ := U * diagonal (fun i => ((hMH.eigenvalues i).sqrt)⁻¹) * Uᵀ
  have hSinvT : Sinvᵀ = Sinv := by
    simp [Sinv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hSinvM : Sinv * M * Sinv = 1 := by
    rw [hMspec]
    dsimp only [Sinv]
    calc U * diagonal (fun i => (Real.sqrt (hMH.eigenvalues i))⁻¹) * Uᵀ *
          (U * diagonal hMH.eigenvalues * Uᵀ) *
          (U * diagonal (fun i => (Real.sqrt (hMH.eigenvalues i))⁻¹) * Uᵀ)
        = U * (diagonal (fun i => (Real.sqrt (hMH.eigenvalues i))⁻¹) *
            ((Uᵀ * U) * diagonal hMH.eigenvalues * ((Uᵀ * U) *
              diagonal (fun i => (Real.sqrt (hMH.eigenvalues i))⁻¹)))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => (Real.sqrt (hMH.eigenvalues i))⁻¹ * hMH.eigenvalues i *
            (Real.sqrt (hMH.eigenvalues i))⁻¹) * Uᵀ := by
          rw [hU2, Matrix.one_mul, Matrix.one_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
          simp only [Matrix.mul_assoc]
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, mul_assoc]
      _ = U * diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [diagonal_apply_eq]
            have hpos : 0 < hMH.eigenvalues i := hM.eigenvalues_pos i
            have hsq : Real.sqrt (hMH.eigenvalues i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
            field_simp [hsq]
            exact (Real.sq_sqrt (le_of_lt hpos)).symm
          · simp [diagonal_apply_ne _ hij]
      _ = 1 := by rw [diagonal_one, Matrix.mul_one, hU1]
  let K : Matrix (Fin D) (Fin D) ℝ := Sinv * N * Sinv
  have hKH : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hNT : Nᵀ = N := hN
    change (Sinv * N * Sinv)ᵀ = Sinv * N * Sinv
    rw [Matrix.transpose_mul (Sinv * N) Sinv, Matrix.transpose_mul Sinv N, hSinvT, hNT, ← Matrix.mul_assoc]
  have hKge1 : ∀ u : Fin D → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (K *ᵥ u) := by
    intro u
    have h1 : u ⬝ᵥ (K *ᵥ u) = (Sinv *ᵥ u) ⬝ᵥ (N *ᵥ (Sinv *ᵥ u)) := by
      dsimp only [K]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hSinvT, Matrix.mulVec_mulVec]
    have h2 : (Sinv *ᵥ u) ⬝ᵥ (M *ᵥ (Sinv *ᵥ u)) = u ⬝ᵥ u := by
      calc (Sinv *ᵥ u) ⬝ᵥ (M *ᵥ (Sinv *ᵥ u))
          = (M *ᵥ (Sinv *ᵥ u)) ⬝ᵥ (Sinv *ᵥ u) := dotProduct_comm _ _
        _ = ((M *ᵥ (Sinv *ᵥ u)) ᵥ* Sinv) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
        _ = (Sinvᵀ *ᵥ (M *ᵥ (Sinv *ᵥ u))) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
        _ = ((Sinv * M * Sinv) *ᵥ u) ⬝ᵥ u := by rw [hSinvT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = u ⬝ᵥ u := by rw [hSinvM, Matrix.one_mulVec]
    rw [h1, ← h2]
    exact hle (Sinv *ᵥ u)
  have hKeig : ∀ i : Fin D, 1 ≤ hKH.eigenvalues i := by
    intro i
    have heq := hKH.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at heq
    have hunit : (⇑(hKH.eigenvectorBasis i)) ⬝ᵥ (⇑(hKH.eigenvectorBasis i)) = 1 := by
      have hn := hKH.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hKH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    rw [heq]
    exact hunit ▸ hKge1 (⇑(hKH.eigenvectorBasis i))
  have hKdet : 1 ≤ K.det := by
    rw [hKH.det_eq_prod_eigenvalues]
    calc (1 : ℝ) = ∏ _i : Fin D, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin D, hKH.eigenvalues i := Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => hKeig i)
  have hSdetM : Sinv.det * Sinv.det * M.det = 1 := by
    have h := congrArg Matrix.det hSinvM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    linarith
  have hSdetN : K.det = Sinv.det * Sinv.det * N.det := by
    dsimp only [K]; rw [Matrix.det_mul, Matrix.det_mul]; ring
  have hSsqPos : 0 < Sinv.det * Sinv.det := by
    have hne : Sinv.det ≠ 0 := by intro h0; rw [h0] at hSdetM; norm_num at hSdetM
    exact mul_self_pos.mpr hne
  nlinarith

/-- If a Euclidean ball `B(c*, ρ)` is contained in the ellipsoid `E(x, A)`, then `ρ^2 * I ≼ A`. -/
private lemma posDef_ball_lower_bound {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (x c : Fin D → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hBall : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - c k) ^ 2 ≤ ρ ^ 2) →
      (y - x) ⬝ᵥ (A⁻¹ *ᵥ (y - x)) ≤ 1) :
    ∀ u : Fin D → ℝ, ρ ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u) := by
  -- First show `∀ z, z ⬝ᵥ (A⁻¹ *ᵥ z) ≤ (1 / ρ^2) * (z ⬝ᵥ z)`, then invert via `posDef_loewner_inv`!
  have hInvBound : ∀ z : Fin D → ℝ, z ⬝ᵥ (A⁻¹ *ᵥ z) ≤ (1 / ρ ^ 2) * (z ⬝ᵥ z) := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp
    · have hzSq : 0 < z ⬝ᵥ z := by
        obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hz
        exact lt_of_lt_of_le (mul_self_pos.mpr hk₀)
          (Finset.single_le_sum (fun k _ => mul_self_nonneg (z k)) (Finset.mem_univ k₀))
      let s : ℝ := ρ / Real.sqrt (z ⬝ᵥ z)
      have hsPos : 0 < s := div_pos hρ (Real.sqrt_pos.mpr hzSq)
      have hBallPlus : ∑ k : Fin D, ((c k + s * z k) - c k) ^ 2 ≤ ρ ^ 2 := by
        have : ∑ k : Fin D, ((c k + s * z k) - c k) ^ 2 = s ^ 2 * (z ⬝ᵥ z) := by
          simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [this]
        dsimp only [s]
        rw [div_pow, Real.sq_sqrt (le_of_lt hzSq), div_mul_cancel₀ _ (ne_of_gt hzSq)]
      have hBallMinus : ∑ k : Fin D, ((c k - s * z k) - c k) ^ 2 ≤ ρ ^ 2 := by
        have : ∑ k : Fin D, ((c k - s * z k) - c k) ^ 2 = s ^ 2 * (z ⬝ᵥ z) := by
          simp only [dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [this]
        dsimp only [s]
        rw [div_pow, Real.sq_sqrt (le_of_lt hzSq), div_mul_cancel₀ _ (ne_of_gt hzSq)]
      have hP := hBall (fun k => c k + s * z k) hBallPlus
      have hM := hBall (fun k => c k - s * z k) hBallMinus
      -- Parallelogram identity for `A⁻¹`
      let d : Fin D → ℝ := c - x
      let w : Fin D → ℝ := s • z
      have hplusEq : (fun k => c k + s * z k) - x = d + w := by funext k; simp [d, w]; ring
      have hminusEq : (fun k => c k - s * z k) - x = d - w := by funext k; simp [d, w]; ring
      rw [hplusEq] at hP
      rw [hminusEq] at hM
      have hsymm : w ⬝ᵥ (A⁻¹ *ᵥ d) = d ⬝ᵥ (A⁻¹ *ᵥ w) := by
        rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
        have ht : A⁻¹ᵀ = A⁻¹ := posDef_inv_isHerm hA
        rw [ht]
      have hpara : (d + w) ⬝ᵥ (A⁻¹ *ᵥ (d + w)) + (d - w) ⬝ᵥ (A⁻¹ *ᵥ (d - w)) =
          2 * (d ⬝ᵥ (A⁻¹ *ᵥ d)) + 2 * (w ⬝ᵥ (A⁻¹ *ᵥ w)) := by
        have hAdd : (d + w) ⬝ᵥ (A⁻¹ *ᵥ (d + w)) =
            d ⬝ᵥ (A⁻¹ *ᵥ d) + d ⬝ᵥ (A⁻¹ *ᵥ w) + w ⬝ᵥ (A⁻¹ *ᵥ d) + w ⬝ᵥ (A⁻¹ *ᵥ w) := by
          rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
        have hSub : (d - w) ⬝ᵥ (A⁻¹ *ᵥ (d - w)) =
            d ⬝ᵥ (A⁻¹ *ᵥ d) - d ⬝ᵥ (A⁻¹ *ᵥ w) - w ⬝ᵥ (A⁻¹ *ᵥ d) + w ⬝ᵥ (A⁻¹ *ᵥ w) := by
          rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
        rw [hAdd, hSub, hsymm]; ring
      have hd0 : 0 ≤ d ⬝ᵥ (A⁻¹ *ᵥ d) := posDef_dot_nonneg (posDef_inv_posDef hA) d
      have hwLe1 : w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ 1 := by linarith
      have hwEq : w ⬝ᵥ (A⁻¹ *ᵥ w) = s ^ 2 * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by
        dsimp only [w]; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
      rw [hwEq] at hwLe1
      have hsSq : s ^ 2 = ρ ^ 2 / (z ⬝ᵥ z) := by
        dsimp only [s]; rw [div_pow, Real.sq_sqrt (le_of_lt hzSq)]
      rw [hsSq] at hwLe1
      have hρSq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have := (div_le_iff₀ hzSq).mp (by
        have h' : ρ ^ 2 * (z ⬝ᵥ (A⁻¹ *ᵥ z)) / (z ⬝ᵥ z) ≤ 1 := by
          simpa [div_mul_eq_mul_div] using hwLe1
        exact h')
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hρSq]
      linarith
  -- Invert `A⁻¹ ≼ (1 / ρ^2) • 1` via `posDef_loewner_inv`
  let B : Matrix (Fin D) (Fin D) ℝ := (1 / ρ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hBpos : B.PosDef := posDef_scale_one (div_pos one_pos (sq_pos_of_pos hρ))
  have hBinv : B⁻¹ = (ρ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
    have hmul : B * ((ρ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) = 1 := by
      dsimp only [B]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      have hne : ρ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hρ)
      simp [hne]
    exact Matrix.inv_eq_right_inv hmul
  have hAAinv : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv (posDef_inv_self hA).2
  have hloew := posDef_loewner_inv (posDef_inv_posDef hA) hBpos (fun u => by
    simpa [B, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hInvBound u)
  intro u
  have hu := hloew u
  rw [hBinv, hAAinv] at hu
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hu

/-- Exact central-cut ellipsoid step: algebraic inverse, containment, determinant shrinkage, and upper Loewner bound. -/
private lemma posDef_ellipsoid_exact_step {D : ℕ} (hD : 3 ≤ D)
    {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (x v : Fin D → ℝ) (hv : v ≠ 0) (hviol : x ⬝ᵥ v ≤ 0) :
    let α := Real.sqrt (v ⬝ᵥ (A *ᵥ v))
    let g := (1 / α) • (A *ᵥ v)
    let x' := x + (1 / ((D : ℝ) + 1)) • g
    let A' := ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) • (A - (2 / ((D : ℝ) + 1)) • Matrix.of (fun i j => g i * g j))
    0 < α ∧ A'.PosDef ∧
    A'.det = ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D * (((D : ℝ) - 1) / ((D : ℝ) + 1)) * A.det ∧
    (∀ y : Fin D → ℝ, (y - x) ⬝ᵥ (A⁻¹ *ᵥ (y - x)) ≤ 1 → 0 ≤ y ⬝ᵥ v →
      (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1) ∧
    (∀ u : Fin D → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤ ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (A *ᵥ u))) := by
  intro α g x' A'
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hD2m1 : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by nlinarith
  have hQpos : 0 < v ⬝ᵥ (A *ᵥ v) := posDef_dot_pos hA hv
  have hαPos : 0 < α := Real.sqrt_pos.mpr hQpos
  have hαSq : α ^ 2 = v ⬝ᵥ (A *ᵥ v) := Real.sq_sqrt (le_of_lt hQpos)
  let w : Fin D → ℝ := (1 / α) • v
  have hAw : A *ᵥ w = g := by dsimp only [w, g]; rw [Matrix.mulVec_smul]
  have hAinvg : A⁻¹ *ᵥ g = w := by
    rw [← hAw, Matrix.mulVec_mulVec, (posDef_inv_self hA).2, Matrix.one_mulVec]
  have hwg : w ⬝ᵥ g = 1 := by
    dsimp only [w, g]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hαSq]
    field_simp [ne_of_gt hαPos]
  have hgw : g ⬝ᵥ w = 1 := by rw [dotProduct_comm, hwg]
  -- Explicit inverse `B'` of `A'`
  let ggT : Matrix (Fin D) (Fin D) ℝ := Matrix.of (fun i j => g i * g j)
  let wwT : Matrix (Fin D) (Fin D) ℝ := Matrix.of (fun i j => w i * w j)
  let B' : Matrix (Fin D) (Fin D) ℝ :=
    (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) • (A⁻¹ + (2 / ((D : ℝ) - 1)) • wwT)
  have hB'Herm : B'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [B']
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul]
    have h1 : A⁻¹ᵀ = A⁻¹ := posDef_inv_isHerm hA
    have h2 : wwTᵀ = wwT := by ext i j; simp [wwT, mul_comm]
    rw [h1, h2]
  have hB'Pos : B'.PosDef := by
    refine posDef_of_dot hB'Herm (fun u hu => ?_)
    have h1 : 0 < u ⬝ᵥ (A⁻¹ *ᵥ u) := posDef_dot_pos (posDef_inv_posDef hA) hu
    have h2 : 0 ≤ u ⬝ᵥ (wwT *ᵥ u) := by
      have : u ⬝ᵥ (wwT *ᵥ u) = (w ⬝ᵥ u) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, wwT, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      rw [this]; exact sq_nonneg _
    have hfac : 0 < ((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2 := div_pos hD2m1 hD2
    have hβ : 0 < 2 / ((D : ℝ) - 1) := div_pos (by norm_num) hDm1
    have hexp : u ⬝ᵥ (B' *ᵥ u) =
        (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) * (u ⬝ᵥ (A⁻¹ *ᵥ u) + (2 / ((D : ℝ) - 1)) * (u ⬝ᵥ (wwT *ᵥ u))) := by
      dsimp only [B']
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        dotProduct_add, dotProduct_smul]
      simp only [smul_eq_mul]
    rw [hexp]; exact mul_pos hfac (add_pos_of_pos_of_nonneg h1 (mul_nonneg (le_of_lt hβ) h2))
  have hA'B' : A' * B' = 1 := by
    have h1 : A * wwT = Matrix.of (fun i j => g i * w j) := by
      ext i j
      simp only [Matrix.mul_apply, wwT, Matrix.of_apply]
      have hrow : ∑ k : Fin D, A i k * (w k * w j) = (A *ᵥ w) i * w j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrow, hAw]
    have h2 : ggT * A⁻¹ = Matrix.of (fun i j => g i * w j) := by
      ext i j
      simp only [Matrix.mul_apply, ggT, Matrix.of_apply]
      have hsymm : ∀ k, A⁻¹ k j = A⁻¹ j k := fun k => by
        have := congrFun (congrFun (posDef_inv_isHerm hA) j) k
        simpa [Matrix.conjTranspose_apply] using this
      have hrow : ∑ k : Fin D, g i * g k * A⁻¹ k j = g i * (A⁻¹ *ᵥ g) j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; rw [hsymm k]; ring
      rw [hrow, hAinvg]
    have h3 : ggT * wwT = Matrix.of (fun i j => g i * w j) := by
      ext i j
      simp only [Matrix.mul_apply, ggT, wwT, Matrix.of_apply]
      have hrow : ∑ k : Fin D, g i * g k * (w k * w j) = g i * (g ⬝ᵥ w) * w j := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrow, hgw, mul_one]
    dsimp only [A', B']
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcoef : ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) = 1 := by
      field_simp [ne_of_gt hD2, ne_of_gt hD2m1]
    rw [hcoef, one_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (posDef_inv_self hA).1, h1, h2, h3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have hzero : (2 / ((D : ℝ) - 1)) - (2 / ((D : ℝ) + 1)) - (2 / ((D : ℝ) + 1)) * (2 / ((D : ℝ) - 1)) = 0 := by
      field_simp [ne_of_gt hD1, ne_of_gt hDm1]; ring
    have hlin : (1 : Matrix (Fin D) (Fin D) ℝ) i j + 2 / ((D : ℝ) - 1) * (g i * w j) -
        (2 / ((D : ℝ) + 1) * (g i * w j) + 2 / ((D : ℝ) + 1) * (2 / ((D : ℝ) - 1)) * (g i * w j)) =
        (1 : Matrix (Fin D) (Fin D) ℝ) i j +
          ((2 / ((D : ℝ) - 1)) - (2 / ((D : ℝ) + 1)) - (2 / ((D : ℝ) + 1)) * (2 / ((D : ℝ) - 1))) * (g i * w j) := by
      ring
    rw [hlin, hzero, zero_mul, add_zero]
  have hA'inv : A'⁻¹ = B' := Matrix.inv_eq_right_inv hA'B'
  have hB'inv : B'⁻¹ = A' := Matrix.inv_eq_left_inv hA'B'
  have hA'Pos : A'.PosDef := hB'inv ▸ posDef_inv_posDef hB'Pos
  -- Determinant via `Matrix.det_one_add_replicateCol_mul_replicateRow`
  have hDet : A'.det = ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D * (((D : ℝ) - 1) / ((D : ℝ) + 1)) * A.det := by
    have hfac : A - (2 / ((D : ℝ) + 1)) • ggT =
        A * (1 + Matrix.replicateCol Unit (-(2 / ((D : ℝ) + 1)) • w) * Matrix.replicateRow Unit g) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ggT, Matrix.of_apply,
        Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply,
        Fintype.sum_unique]
      have hrow : ∑ k : Fin D, A i k * (-(2 / ((D : ℝ) + 1)) * w k * g j) =
          -(2 / ((D : ℝ) + 1)) * ((A *ᵥ w) i * g j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrow, hAw]; ring
    dsimp only [A']
    rw [Matrix.det_smul, Fintype.card_fin, hfac, Matrix.det_mul,
      Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hgw]
    have hcoef : 1 + -(2 / ((D : ℝ) + 1)) * 1 = ((D : ℝ) - 1) / ((D : ℝ) + 1) := by
      field_simp [ne_of_gt hD1]; ring
    rw [hcoef]; ring
  -- Containment
  have hCont : ∀ y : Fin D → ℝ, (y - x) ⬝ᵥ (A⁻¹ *ᵥ (y - x)) ≤ 1 → 0 ≤ y ⬝ᵥ v →
      (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1 := by
    intro y hyE hyPos
    rw [hA'inv]
    let d : Fin D → ℝ := y - x
    let c : ℝ := 1 / ((D : ℝ) + 1)
    let s : ℝ := d ⬝ᵥ w
    have hs0 : 0 ≤ s := by
      have hdv : d ⬝ᵥ v = y ⬝ᵥ v - x ⬝ᵥ v := by dsimp only [d]; rw [sub_dotProduct]
      have : s = (1 / α) * (d ⬝ᵥ v) := by dsimp only [s, w]; rw [dotProduct_smul, smul_eq_mul]
      rw [this, hdv]; exact mul_nonneg (by positivity) (by linarith)
    have hs1 : s ≤ 1 := by
      have hcs := posDef_cauchy_schwarz (posDef_inv_posDef hA) d g
      have hdg : d ⬝ᵥ (A⁻¹ *ᵥ g) = s := by rw [hAinvg]
      have hgg : g ⬝ᵥ (A⁻¹ *ᵥ g) = 1 := by rw [hAinvg, hgw]
      rw [hdg, hgg, mul_one] at hcs
      have hsq : s ^ 2 ≤ 1 := le_trans hcs hyE
      nlinarith
    have hyx' : y - x' = d - c • g := by
      funext k; simp [d, x', c]; ring
    rw [hyx']
    have h1 : (d - c • g) ⬝ᵥ (A⁻¹ *ᵥ (d - c • g)) = d ⬝ᵥ (A⁻¹ *ᵥ d) - 2 * c * s + c ^ 2 := by
      have hsymm : g ⬝ᵥ (A⁻¹ *ᵥ d) = d ⬝ᵥ (A⁻¹ *ᵥ g) := by
        rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
        have ht : A⁻¹ᵀ = A⁻¹ := posDef_inv_isHerm hA
        rw [ht]
      have hdg : d ⬝ᵥ (A⁻¹ *ᵥ g) = s := by rw [hAinvg]
      have hgg : g ⬝ᵥ (A⁻¹ *ᵥ g) = 1 := by rw [hAinvg, hgw]
      calc (d - c • g) ⬝ᵥ (A⁻¹ *ᵥ (d - c • g))
          = d ⬝ᵥ (A⁻¹ *ᵥ d) - c * (d ⬝ᵥ (A⁻¹ *ᵥ g)) - c * (g ⬝ᵥ (A⁻¹ *ᵥ d)) + c * c * (g ⬝ᵥ (A⁻¹ *ᵥ g)) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub]
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        _ = d ⬝ᵥ (A⁻¹ *ᵥ d) - 2 * c * s + c ^ 2 := by rw [hsymm, hdg, hgg]; ring
    have h2 : (d - c • g) ⬝ᵥ (wwT *ᵥ (d - c • g)) = (s - c) ^ 2 := by
      have hdot : w ⬝ᵥ (d - c • g) = s - c := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hwg, dotProduct_comm]
        dsimp only [s]; ring
      have hquad : ∀ u : Fin D → ℝ, u ⬝ᵥ (wwT *ᵥ u) = (w ⬝ᵥ u) ^ 2 := fun u => by
        simp only [dotProduct, Matrix.mulVec, wwT, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      rw [hquad, hdot]
    have hB'exp : (d - c • g) ⬝ᵥ (B' *ᵥ (d - c • g)) =
        (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) *
          ((d - c • g) ⬝ᵥ (A⁻¹ *ᵥ (d - c • g)) + (2 / ((D : ℝ) - 1)) * ((d - c • g) ⬝ᵥ (wwT *ᵥ (d - c • g)))) := by
      dsimp only [B']
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        dotProduct_add, dotProduct_smul]
      simp only [smul_eq_mul]
    rw [hB'exp, h1, h2]
    have halg : (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) *
        (1 - 2 * c * s + c ^ 2 + (2 / ((D : ℝ) - 1)) * (s - c) ^ 2) =
        1 - (2 * ((D : ℝ) + 1) / (D : ℝ) ^ 2) * s * (1 - s) := by
      dsimp only [c]
      field_simp [ne_of_gt hD2, ne_of_gt hD1, ne_of_gt hDm1]; ring
    have hle : (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) *
        (d ⬝ᵥ (A⁻¹ *ᵥ d) - 2 * c * s + c ^ 2 + (2 / ((D : ℝ) - 1)) * (s - c) ^ 2) ≤
        (((D : ℝ) ^ 2 - 1) / (D : ℝ) ^ 2) *
        (1 - 2 * c * s + c ^ 2 + (2 / ((D : ℝ) - 1)) * (s - c) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (le_of_lt hD2m1) (le_of_lt hD2))
    rw [halg] at hle
    have hnonneg : 0 ≤ (2 * ((D : ℝ) + 1) / (D : ℝ) ^ 2) * s * (1 - s) := by
      have hfac : 0 ≤ 2 * ((D : ℝ) + 1) / (D : ℝ) ^ 2 := by positivity
      have hs1' : 0 ≤ 1 - s := by linarith
      exact mul_nonneg (mul_nonneg hfac hs0) hs1'
    linarith
  -- Upper Loewner bound: `A' ≼ (D^2 / (D^2 - 1)) * A`
  have hUpper : ∀ u : Fin D → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤ ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (A *ᵥ u)) := by
    intro u
    have hgg : 0 ≤ u ⬝ᵥ (ggT *ᵥ u) := by
      have : u ⬝ᵥ (ggT *ᵥ u) = (g ⬝ᵥ u) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, ggT, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
      rw [this]; exact sq_nonneg _
    have hexp : u ⬝ᵥ (A' *ᵥ u) =
        ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (A *ᵥ u) - (2 / ((D : ℝ) + 1)) * (u ⬝ᵥ (ggT *ᵥ u))) := by
      dsimp only [A', ggT]
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_smul,
        dotProduct_sub, dotProduct_smul]
      simp only [smul_eq_mul]
    rw [hexp]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt hD2) (le_of_lt hD2m1))
    have : 0 ≤ (2 / ((D : ℝ) + 1)) * (u ⬝ᵥ (ggT *ᵥ u)) := mul_nonneg (by positivity) hgg
    linarith
  exact ⟨hαPos, hA'Pos, hDet, hCont, hUpper⟩

/-- Determinant shrinkage inequality: for `D ≥ 3` and `δ = 1 / (12 * D^2)`,
`(1 + 2 * δ)^D * (D^2 / (D^2 - 1))^D * ((D - 1) / (D + 1)) ≤ exp (-1 / (6 * D))`. -/
private lemma ellipsoid_det_shrink_factor {D : ℕ} (hD : 3 ≤ D) :
    (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D *
      (((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D * (((D : ℝ) - 1) / ((D : ℝ) + 1))) ≤
      Real.exp (-1 / (6 * (D : ℝ))) := by
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by linarith
  have hDm1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hD2m1 : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have h1 : (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D ≤ Real.exp (1 / (6 * (D : ℝ))) := by
    have ha : 1 + 2 * (1 / (12 * (D : ℝ) ^ 2)) ≤ Real.exp (1 / (6 * (D : ℝ) ^ 2)) := by
      have h := Real.add_one_le_exp (1 / (6 * (D : ℝ) ^ 2))
      have heq : 1 + 2 * (1 / (12 * (D : ℝ) ^ 2)) = 1 / (6 * (D : ℝ) ^ 2) + 1 := by ring
      linarith
    calc (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D
        ≤ (Real.exp (1 / (6 * (D : ℝ) ^ 2))) ^ D := pow_le_pow_left₀ (by positivity) ha D
      _ = Real.exp ((D : ℝ) * (1 / (6 * (D : ℝ) ^ 2))) := (Real.exp_nat_mul _ D).symm
      _ = Real.exp (1 / (6 * (D : ℝ))) := by congr 1; field_simp [ne_of_gt hDpos]
  have h2 : ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D ≤ Real.exp ((D : ℝ) / ((D : ℝ) ^ 2 - 1)) := by
    have ha : (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1) ≤ Real.exp (1 / ((D : ℝ) ^ 2 - 1)) := by
      have h := Real.add_one_le_exp (1 / ((D : ℝ) ^ 2 - 1))
      have heq : (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1) = 1 / ((D : ℝ) ^ 2 - 1) + 1 := by
        field_simp [ne_of_gt hD2m1]; ring
      linarith
    calc ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D
        ≤ (Real.exp (1 / ((D : ℝ) ^ 2 - 1))) ^ D := pow_le_pow_left₀ (by positivity) ha D
      _ = Real.exp ((D : ℝ) * (1 / ((D : ℝ) ^ 2 - 1))) := (Real.exp_nat_mul _ D).symm
      _ = Real.exp ((D : ℝ) / ((D : ℝ) ^ 2 - 1)) := by congr 1; ring
  have h3 : ((D : ℝ) - 1) / ((D : ℝ) + 1) ≤ Real.exp (-2 / ((D : ℝ) + 1)) := by
    have h := Real.add_one_le_exp (-2 / ((D : ℝ) + 1))
    have heq : ((D : ℝ) - 1) / ((D : ℝ) + 1) = -2 / ((D : ℝ) + 1) + 1 := by
      field_simp [ne_of_gt hD1]; ring
    linarith
  have hcomb : (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D *
      (((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D * (((D : ℝ) - 1) / ((D : ℝ) + 1))) ≤
      Real.exp (1 / (6 * (D : ℝ)) + (D : ℝ) / ((D : ℝ) ^ 2 - 1) + (-2 / ((D : ℝ) + 1))) := by
    rw [Real.exp_add, Real.exp_add, mul_assoc]
    exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity) (by positivity)
  refine le_trans hcomb (Real.exp_le_exp.mpr ?_)
  have hdiff : 1 / (6 * (D : ℝ)) + (D : ℝ) / ((D : ℝ) ^ 2 - 1) + (-2 / ((D : ℝ) + 1)) - (-1 / (6 * (D : ℝ))) =
      -((2 * (D : ℝ) ^ 2 - 6 * (D : ℝ) + 1) / (3 * (D : ℝ) * ((D : ℝ) ^ 2 - 1))) := by
    field_simp [ne_of_gt hDpos, ne_of_gt hD1, ne_of_gt hD2m1]; ring
  have hnum : 0 ≤ 2 * (D : ℝ) ^ 2 - 6 * (D : ℝ) + 1 := by nlinarith
  have hden : 0 < 3 * (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by positivity
  have hneg : -((2 * (D : ℝ) ^ 2 - 6 * (D : ℝ) + 1) / (3 * (D : ℝ) * ((D : ℝ) ^ 2 - 1))) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg hnum (le_of_lt hden))
  linarith

/-- Perturbed dilated ellipsoid step: absorbs entrywise rounding errors `ε_x, ε_A` into dilation `δ = 1 / (12 * D^2)`. -/
private lemma ellipsoid_perturbation_step {D : ℕ} (hD : 3 ≤ D)
    {A' A_next : Matrix (Fin D) (Fin D) ℝ} (hA' : A'.PosDef) (hAnH : A_next.IsHermitian)
    (x' x_next c : Fin D → ℝ) {ρ εx εA : ℝ} (hρ : 0 < ρ) (hεx : 0 ≤ εx) (hεA : 0 ≤ εA)
    (hBall' : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - c k) ^ 2 ≤ ρ ^ 2) →
      (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1)
    (hErrX : ∀ i, |x_next i - x' i| ≤ εx)
    (hErrA : ∀ i j, |A_next i j - (1 + 1 / (12 * (D : ℝ) ^ 2)) * A' i j| ≤ εA)
    (hSmallA : (D : ℝ) * εA ≤ (1 / (24 * (D : ℝ) ^ 2)) * ρ ^ 2)
    (hSmallX : (D : ℝ) * εx ≤ (1 / (100 * (D : ℝ) ^ 2)) * ρ) :
    let δ := 1 / (12 * (D : ℝ) ^ 2)
    A_next.PosDef ∧
    (∀ u : Fin D → ℝ, (1 + δ / 2) * (u ⬝ᵥ (A' *ᵥ u)) ≤ u ⬝ᵥ (A_next *ᵥ u)) ∧
    (∀ u : Fin D → ℝ, u ⬝ᵥ (A_next *ᵥ u) ≤ (1 + 2 * δ) * (u ⬝ᵥ (A' *ᵥ u))) ∧
    (∀ y : Fin D → ℝ, (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1 →
      (y - x_next) ⬝ᵥ (A_next⁻¹ *ᵥ (y - x_next)) ≤ 1) ∧
    A_next.det ≤ (1 + 2 * δ) ^ D * A'.det := by
  intro δ
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hδPos : 0 < δ := by dsimp only [δ]; positivity
  have hLowerA' := posDef_ball_lower_bound hA' x' c hρ hBall'
  -- Entrywise error implies quadratic-form error `|u^T E u| ≤ D * εA * (u ⬝ᵥ u)`
  have hQuadErr : ∀ u : Fin D → ℝ,
      |u ⬝ᵥ (A_next *ᵥ u) - (1 + δ) * (u ⬝ᵥ (A' *ᵥ u))| ≤ (D : ℝ) * εA * (u ⬝ᵥ u) := by
    intro u
    have hexp : u ⬝ᵥ (A_next *ᵥ u) - (1 + δ) * (u ⬝ᵥ (A' *ᵥ u)) =
        ∑ i : Fin D, ∑ j : Fin D, u i * (A_next i j - (1 + δ) * A' i j) * u j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hexp]
    have habs : |∑ i : Fin D, ∑ j : Fin D, u i * (A_next i j - (1 + δ) * A' i j) * u j| ≤
        εA * (∑ i : Fin D, |u i|) ^ 2 := by
      calc |∑ i : Fin D, ∑ j : Fin D, u i * (A_next i j - (1 + δ) * A' i j) * u j|
          ≤ ∑ i : Fin D, |∑ j : Fin D, u i * (A_next i j - (1 + δ) * A' i j) * u j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin D, ∑ j : Fin D, |u i * (A_next i j - (1 + δ) * A' i j) * u j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin D, ∑ j : Fin D, εA * (|u i| * |u j|) := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            rw [abs_mul, abs_mul]
            have h1 := hErrA i j
            have h2 : 0 ≤ |u i| * |u j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
            nlinarith [abs_nonneg (u i), abs_nonneg (u j)]
        _ = εA * (∑ i : Fin D, |u i|) ^ 2 := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    have hcs1 : (∑ i : Fin D, |u i|) ^ 2 ≤ (D : ℝ) * (u ⬝ᵥ u) := by
      have h0 : (0 : ℝ) ≤ ∑ i : Fin D, ∑ j : Fin D, (|u i| - |u j|) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp2 : ∑ i : Fin D, ∑ j : Fin D, (|u i| - |u j|) ^ 2 =
          2 * ((D : ℝ) * (u ⬝ᵥ u) - (∑ i : Fin D, |u i|) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sq_abs]
        have h1 : ∑ i : Fin D, ∑ _j : Fin D, (u i) ^ 2 = (D : ℝ) * (u ⬝ᵥ u) := by
          simp [dotProduct, sq, Finset.mul_sum, mul_comm]
        have h2 : ∑ _i : Fin D, ∑ j : Fin D, (u j) ^ 2 = (D : ℝ) * (u ⬝ᵥ u) := by
          simp [dotProduct, sq]
        have h3 : ∑ i : Fin D, ∑ j : Fin D, 2 * |u i| * |u j| = 2 * (∑ i : Fin D, |u i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        linarith
      linarith
    calc |∑ i : Fin D, ∑ j : Fin D, u i * (A_next i j - (1 + δ) * A' i j) * u j|
        ≤ εA * (∑ i : Fin D, |u i|) ^ 2 := habs
      _ ≤ εA * ((D : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hcs1 hεA
      _ = (D : ℝ) * εA * (u ⬝ᵥ u) := by ring
  have hLoewLow : ∀ u : Fin D → ℝ, (1 + δ / 2) * (u ⬝ᵥ (A' *ᵥ u)) ≤ u ⬝ᵥ (A_next *ᵥ u) := by
    intro u
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have h1 := (abs_le.mp (hQuadErr u)).1
    have h2 : (D : ℝ) * εA * (u ⬝ᵥ u) ≤ (δ / 2) * (u ⬝ᵥ (A' *ᵥ u)) := by
      have hδ2 : δ / 2 = 1 / (24 * (D : ℝ) ^ 2) := by dsimp only [δ]; ring
      rw [hδ2]
      calc (D : ℝ) * εA * (u ⬝ᵥ u)
          ≤ ((1 / (24 * (D : ℝ) ^ 2)) * ρ ^ 2) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hSmallA huu
        _ = (1 / (24 * (D : ℝ) ^ 2)) * (ρ ^ 2 * (u ⬝ᵥ u)) := by ring
        _ ≤ (1 / (24 * (D : ℝ) ^ 2)) * (u ⬝ᵥ (A' *ᵥ u)) := mul_le_mul_of_nonneg_left (hLowerA' u) (by positivity)
    linarith
  have hLoewHigh : ∀ u : Fin D → ℝ, u ⬝ᵥ (A_next *ᵥ u) ≤ (1 + 2 * δ) * (u ⬝ᵥ (A' *ᵥ u)) := by
    intro u
    have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    have h1 := (abs_le.mp (hQuadErr u)).2
    have h2 : (D : ℝ) * εA * (u ⬝ᵥ u) ≤ δ * (u ⬝ᵥ (A' *ᵥ u)) := by
      have hδ2 : δ / 2 = 1 / (24 * (D : ℝ) ^ 2) := by dsimp only [δ]; ring
      have hA'0 : 0 ≤ u ⬝ᵥ (A' *ᵥ u) := posDef_dot_nonneg hA' u
      calc (D : ℝ) * εA * (u ⬝ᵥ u)
          ≤ ((1 / (24 * (D : ℝ) ^ 2)) * ρ ^ 2) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hSmallA huu
        _ = (δ / 2) * (ρ ^ 2 * (u ⬝ᵥ u)) := by rw [hδ2]; ring
        _ ≤ (δ / 2) * (u ⬝ᵥ (A' *ᵥ u)) := mul_le_mul_of_nonneg_left (hLowerA' u) (by positivity)
        _ ≤ δ * (u ⬝ᵥ (A' *ᵥ u)) := by nlinarith
    linarith
  have hAnPos : A_next.PosDef := by
    refine posDef_of_dot hAnH (fun u hu => ?_)
    have hpos : 0 < u ⬝ᵥ (A' *ᵥ u) := posDef_dot_pos hA' hu
    have := hLoewLow u
    nlinarith
  -- Containment: `y ∈ E' → y ∈ E_next`
  have hCont : ∀ y : Fin D → ℝ, (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1 →
      (y - x_next) ⬝ᵥ (A_next⁻¹ *ᵥ (y - x_next)) ≤ 1 := by
    intro y hy
    -- First bound `A_next⁻¹ ≼ (1 + δ/2)⁻¹ A'⁻¹`
    let Mlow : Matrix (Fin D) (Fin D) ℝ := (1 + δ / 2) • A'
    have hMlowPos : Mlow.PosDef := by
      refine posDef_of_dot (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]; exact congrArg ((1 + δ / 2) • ·) hA'.isHermitian)
        (fun u hu => ?_)
      have hpos : 0 < u ⬝ᵥ (A' *ᵥ u) := posDef_dot_pos hA' hu
      simp only [Mlow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith
    have hMlowInv : Mlow⁻¹ = (1 + δ / 2)⁻¹ • A'⁻¹ := by
      apply Matrix.inv_eq_right_inv
      dsimp only [Mlow]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      exact (posDef_inv_self hA').1
    have hInvCmp := posDef_loewner_inv hMlowPos hAnPos (fun u => by
      simpa [Mlow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hLoewLow u)
    have hStep1 : (y - x_next) ⬝ᵥ (A_next⁻¹ *ᵥ (y - x_next)) ≤
        (1 + δ / 2)⁻¹ * ((y - x_next) ⬝ᵥ (A'⁻¹ *ᵥ (y - x_next))) := by
      have h := hInvCmp (y - x_next)
      rw [hMlowInv] at h
      simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using h
    -- Second bound `Δ^T A'⁻¹ Δ ≤ (δ / 8)^2` using `ρ^2 I ≼ A' → A'⁻¹ ≼ ρ⁻² I`
    let Δ : Fin D → ℝ := x' - x_next
    have hΔsq : Δ ⬝ᵥ Δ ≤ (D : ℝ) * εx ^ 2 := by
      calc ∑ k : Fin D, Δ k * Δ k
          ≤ ∑ _k : Fin D, εx ^ 2 := by
            apply Finset.sum_le_sum; intro k _
            have h1 : |Δ k| ≤ εx := by
              have := hErrX k
              simpa [Δ, abs_sub_comm] using this
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (D : ℝ) * εx ^ 2 := by simp
    let Bρ : Matrix (Fin D) (Fin D) ℝ := (ρ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)
    have hBρPos : Bρ.PosDef := posDef_scale_one (sq_pos_of_pos hρ)
    have hBρInv : Bρ⁻¹ = (ρ ^ 2)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℝ) := by
      apply Matrix.inv_eq_right_inv
      dsimp only [Bρ]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hρ)), one_smul]
    have hA'invBound := posDef_loewner_inv hBρPos hA' (fun u => by
      simpa [Bρ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hLowerA' u)
    have hΔA' : Δ ⬝ᵥ (A'⁻¹ *ᵥ Δ) ≤ (δ / 8) ^ 2 := by
      have h1 := hA'invBound Δ
      rw [hBρInv] at h1
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      have h2 : (D : ℝ) * εx ^ 2 ≤ ((1 / (100 * (D : ℝ) ^ 2)) * ρ) ^ 2 := by
        have hsq : ((D : ℝ) * εx) ^ 2 ≤ ((1 / (100 * (D : ℝ) ^ 2)) * ρ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hSmallX 2
        have : (D : ℝ) * εx ^ 2 ≤ ((D : ℝ) * εx) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg εx]
        linarith
      have h3 : (ρ ^ 2)⁻¹ * ((D : ℝ) * εx ^ 2) ≤ (1 / (100 * (D : ℝ) ^ 2)) ^ 2 := by
        calc (ρ ^ 2)⁻¹ * ((D : ℝ) * εx ^ 2)
            ≤ (ρ ^ 2)⁻¹ * ((1 / (100 * (D : ℝ) ^ 2)) * ρ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (1 / (100 * (D : ℝ) ^ 2)) ^ 2 := by
              rw [mul_pow]; field_simp [ne_of_gt hρ]
      have h4 : (1 / (100 * (D : ℝ) ^ 2)) ^ 2 ≤ (δ / 8) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp only [δ]
        have : 0 < (D : ℝ) ^ 2 := by positivity
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hΔsq (by positivity)) (le_trans h3 h4))
    -- Expand `(w + Δ)^T A'⁻¹ (w + Δ)` via Cauchy-Schwarz
    let w : Fin D → ℝ := y - x'
    have hyx : y - x_next = w + Δ := by funext k; simp [w, Δ]
    rw [hyx] at hStep1 ⊢
    have hsymm : Δ ⬝ᵥ (A'⁻¹ *ᵥ w) = w ⬝ᵥ (A'⁻¹ *ᵥ Δ) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
      have ht : A'⁻¹ᵀ = A'⁻¹ := posDef_inv_isHerm hA'
      rw [ht]
    have hexp : (w + Δ) ⬝ᵥ (A'⁻¹ *ᵥ (w + Δ)) =
        w ⬝ᵥ (A'⁻¹ *ᵥ w) + 2 * (w ⬝ᵥ (A'⁻¹ *ᵥ Δ)) + Δ ⬝ᵥ (A'⁻¹ *ᵥ Δ) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]; ring
    have hcs := posDef_cauchy_schwarz (posDef_inv_posDef hA') w Δ
    have hcross : w ⬝ᵥ (A'⁻¹ *ᵥ Δ) ≤ δ / 8 := by
      have hsq : (w ⬝ᵥ (A'⁻¹ *ᵥ Δ)) ^ 2 ≤ (δ / 8) ^ 2 := by
        calc (w ⬝ᵥ (A'⁻¹ *ᵥ Δ)) ^ 2
            ≤ (w ⬝ᵥ (A'⁻¹ *ᵥ w)) * (Δ ⬝ᵥ (A'⁻¹ *ᵥ Δ)) := hcs
          _ ≤ 1 * (δ / 8) ^ 2 := mul_le_mul hy hΔA' (posDef_dot_nonneg (posDef_inv_posDef hA') Δ) (by norm_num)
          _ = (δ / 8) ^ 2 := one_mul _
      nlinarith
    have hδle1 : δ ≤ 1 := by
      dsimp only [δ]; rw [div_le_one (by positivity)]
      have : (9 : ℝ) ≤ (D : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      linarith
    have hsumLe : (w + Δ) ⬝ᵥ (A'⁻¹ *ᵥ (w + Δ)) ≤ 1 + δ / 2 := by
      rw [hexp]; nlinarith
    calc (w + Δ) ⬝ᵥ (A_next⁻¹ *ᵥ (w + Δ))
        ≤ (1 + δ / 2)⁻¹ * ((w + Δ) ⬝ᵥ (A'⁻¹ *ᵥ (w + Δ))) := hStep1
      _ ≤ (1 + δ / 2)⁻¹ * (1 + δ / 2) := mul_le_mul_of_nonneg_left hsumLe (by positivity)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  -- Determinant upper bound via `posDef_det_le_det`
  have hDet : A_next.det ≤ (1 + 2 * δ) ^ D * A'.det := by
    let Mhi : Matrix (Fin D) (Fin D) ℝ := (1 + 2 * δ) • A'
    have hMhiH : Mhi.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
      exact congrArg ((1 + 2 * δ) • ·) hA'.isHermitian
    have h := posDef_det_le_det hAnPos hMhiH (fun u => by
      simpa [Mhi, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hLoewHigh u)
    simpa [Mhi, Matrix.det_smul, Fintype.card_fin] using h
  exact ⟨hAnPos, hLoewLow, hLoewHigh, hCont, hDet⟩

/-! ### 2D. Fixed-Point Integer Ellipsoid Algorithm and Correctness Proof -/

/-- Truncated division of an integer by a positive natural number (rounds toward 0, error ≤ 1). -/
def divIntPos (a : ℤ) (b : ℕ) : ℤ :=
  if 0 ≤ a then (a.toNat / b : ℕ) else -(((-a).toNat / b : ℕ) : ℤ)

lemma divIntPos_err (a : ℤ) {b : ℕ} (hb : 0 < b) :
    |(divIntPos a b : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  unfold divIntPos
  by_cases ha : 0 ≤ a
  · rw [if_pos ha]
    have hdm : b * (a.toNat / b) + a.toNat % b = a.toNat := Nat.div_add_mod a.toNat b
    have hmod : a.toNat % b < b := Nat.mod_lt a.toNat hb
    have haEq : (a : ℝ) = (a.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg ha).symm
    have hdmR : (b : ℝ) * ((a.toNat / b : ℕ) : ℝ) + ((a.toNat % b : ℕ) : ℝ) = (a.toNat : ℝ) := by
      exact_mod_cast hdm
    have hmodR : ((a.toNat % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hmod
    rw [Int.cast_natCast, haEq, abs_le]
    constructor
    · have : (a.toNat : ℝ) / (b : ℝ) - ((a.toNat / b : ℕ) : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hbR]; nlinarith
      linarith
    · have : ((a.toNat / b : ℕ) : ℝ) ≤ (a.toNat : ℝ) / (b : ℝ) := by
        rw [le_div_iff₀ hbR]; nlinarith
      linarith
  · rw [if_neg ha]
    have hna : 0 ≤ -a := by omega
    let k := (-a).toNat
    have hdm : b * (k / b) + k % b = k := Nat.div_add_mod k b
    have hmod : k % b < b := Nat.mod_lt k hb
    have haEq : (a : ℝ) = -(k : ℝ) := by
      have : (-a : ℤ) = (k : ℤ) := (Int.toNat_of_nonneg hna).symm
      have : (a : ℤ) = -(k : ℤ) := by omega
      exact_mod_cast this
    have hdmR : (b : ℝ) * ((k / b : ℕ) : ℝ) + ((k % b : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hdm
    have hmodR : ((k % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hmod
    rw [Int.cast_neg, Int.cast_natCast, haEq, abs_le]
    constructor
    · rw [neg_div, sub_neg_eq_add]
      have : (k : ℝ) / (b : ℝ) - ((k / b : ℕ) : ℝ) ≥ 0 := by
        rw [ge_iff_le, sub_nonneg, le_div_iff₀ hbR]; nlinarith
      linarith
    · rw [neg_div, sub_neg_eq_add]
      have : (k : ℝ) / (b : ℝ) - ((k / b : ℕ) : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hbR]; nlinarith
      linarith

lemma divIntPos_abs_le (a : ℤ) (b : ℕ) : (divIntPos a b).natAbs ≤ a.natAbs := by
  unfold divIntPos
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, Int.natAbs_natCast]
    exact le_trans (Nat.div_le_self _ _) (by omega)
  · rw [if_neg ha, Int.natAbs_neg, Int.natAbs_natCast]
    exact le_trans (Nat.div_le_self _ _) (by omega)

def dotInt (u v : List ℤ) : ℤ :=
  (List.zipWith (· * ·) u v).sum

def matVecInt (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map (fun row => dotInt row v)

def ellScaleExp (D : ℕ) : ℕ := 1000 * D * D
def ellCapExp (D : ℕ) : ℕ := 1300 * D * D
def ellIters (D : ℕ) : ℕ := 60 * D ^ 4

/-- One fixed-point integer ellipsoid step on `(X, M)` (scaled by `S = 2^(1000*D^2)`),
with an unconditional bit-size guard `Mcap = 2^(1300*D^2)` so infeasible inputs never blow up. -/
def ellipsoidStepInt (D : ℕ) (S Mcap : ℕ) (V : List (List ℤ))
    (st : List ℤ × List (List ℤ)) : List ℤ × List (List ℤ) :=
  let X := st.1
  let M := st.2
  let viols := V.filter (fun v => decide (dotInt X v ≤ 0))
  match viols with
  | [] => st
  | v :: _ =>
    let Mv := matVecInt M v
    let Q := dotInt v Mv
    let qMin : ℤ := ((S / (4 * D * D) : ℕ) : ℤ)
    if decide (Q < qMin) || decide (Q ≤ 0) then st
    else
      let α := Nat.sqrt (Q.toNat * S)
      if decide (α = 0) then st
      else
        let g : List ℤ := Mv.map (fun val => divIntPos (val * (S : ℤ)) α)
        let X' : List ℤ := List.zipWith (fun xi gi => xi + divIntPos gi (D + 1)) X g
        let c1 : ℤ := ((12 * D * D + 1 : ℕ) : ℤ) * ((D * D : ℕ) : ℤ)
        let den : ℕ := 12 * D * D * (D * D - 1) * (D + 1) * S
        let M' : List (List ℤ) :=
          (List.range D).map (fun i =>
            let row := M[i]?.getD []
            let gi := g[i]?.getD 0
            (List.range D).map (fun j =>
              let mij := row[j]?.getD 0
              let gj := g[j]?.getD 0
              let num := c1 * ((((D + 1) * S : ℕ) : ℤ) * mij - 2 * gi * gj)
              divIntPos num den))
        let okX := X'.all (fun z => decide (z.natAbs ≤ Mcap))
        let okM := M'.all (fun row => row.all (fun z => decide (z.natAbs ≤ Mcap)))
        if okX && okM then (X', M') else st

def initEllipsoidInt (D : ℕ) (S : ℕ) : List ℤ × List (List ℤ) :=
  let r0SqS : ℤ := ((2 ^ (6 * D * D) * S : ℕ) : ℤ)
  (List.replicate D 0,
   (List.range D).map (fun i => (List.range D).map (fun j => if decide (i = j) then r0SqS else 0)))

def ellipsoidRunInt (D : ℕ) (S Mcap : ℕ) (V : List (List ℤ)) (steps : ℕ) :
    List ℤ × List (List ℤ) :=
  (List.replicate steps true).foldl (fun st _ => ellipsoidStepInt D S Mcap V st) (initEllipsoidInt D S)

/-! ### Helper Conversion Between `List ℤ` and `Fin D → ℝ` / `Matrix (Fin D) (Fin D) ℝ` -/

private noncomputable def listToVecR (D : ℕ) (S : ℕ) (xs : List ℤ) : Fin D → ℝ :=
  fun i => (xs[i.val]?.getD 0 : ℝ) / (S : ℝ)

private noncomputable def listToMatR (D : ℕ) (S : ℕ) (M : List (List ℤ)) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => ((M[i.val]?.getD [])[j.val]?.getD 0 : ℝ) / (S : ℝ)

private lemma mul_sq_add_le {D a b c : ℕ} (hD : 3 ≤ D) (h : a * 9 + c ≤ b * 9) :
    a * D * D + c ≤ b * D * D := by
  have hD2 : 9 ≤ D * D := Nat.mul_le_mul hD hD
  have ha : a * D * D = a * (D * D) := by ring
  have hb : b * D * D = b * (D * D) := by ring
  rw [ha, hb]
  by_cases hab : a ≤ b
  · have hsub : a * 9 + (b - a) * 9 = b * 9 := by rw [← Nat.add_mul, Nat.add_sub_of_le hab]
    have hc : c ≤ (b - a) * 9 := by omega
    have hmul : (b - a) * 9 ≤ (b - a) * (D * D) := Nat.mul_le_mul_left (b - a) hD2
    have hadd : a * (D * D) + (b - a) * (D * D) = b * (D * D) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hab]
    omega
  · omega

private lemma ellipsoid_upper_coef_le {D : ℕ} (hD : 3 ≤ D) :
    (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ≤ 1 + 2 / (D : ℝ) ^ 2 := by
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD2m1 : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by nlinarith
  rw [show 1 + 2 * (1 / (12 * (D : ℝ) ^ 2)) = (6 * (D : ℝ) ^ 2 + 1) / (6 * (D : ℝ) ^ 2) by field_simp; ring]
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have : (1 + 2 / (D : ℝ) ^ 2) * (6 * (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 - 1)) =
      6 * (D : ℝ) ^ 4 + 6 * (D : ℝ) ^ 2 - 12 := by field_simp; ring
  rw [this]; nlinarith

private lemma nat_ell_bounds {D : ℕ} (hD : 3 ≤ D) :
    2 * D * D ≤ 2 ^ (10 * D * D) ∧
    1 + 8 * D ^ 3 ≤ 2 ^ (20 * D * D) ∧
    96 * D ^ 5 ≤ 2 ^ (550 * D * D) ∧
    200 * D ^ 4 ≤ 2 ^ (775 * D * D) ∧
    (D + 1) * (2 * D) ≤ 3 * D ^ 3 := by
  have hD2 : 3 * D ≤ D * D := Nat.mul_le_mul_right D hD
  have hlt : D < 2 ^ D := Nat.lt_two_pow_self
  have hle : D ≤ 2 ^ D := le_of_lt hlt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 2 * D * D = 2 * (D * D) := by ring
      _ ≤ 2 * (2 ^ D * 2 ^ D) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hle hle)
      _ = 2 ^ (2 * D + 1) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      _ ≤ 2 ^ (10 * D * D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · have hD3pos : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D (by omega)
    calc 1 + 8 * D ^ 3 ≤ 9 * D ^ 3 := by omega
      _ ≤ 16 * (2 ^ D) ^ 3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hle 3)
      _ = 2 ^ (3 * D + 4) := by rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (20 * D * D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · calc 96 * D ^ 5 ≤ 128 * (2 ^ D) ^ 5 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hle 5)
      _ = 2 ^ (5 * D + 7) := by rw [← pow_mul, show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (550 * D * D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · calc 200 * D ^ 4 ≤ 256 * (2 ^ D) ^ 4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hle 4)
      _ = 2 ^ (4 * D + 8) := by rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (775 * D * D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · have hD3 : D ^ 3 = D * D * D := by ring
    rw [hD3]; nlinarith

private lemma dotInt_eq_sum {D : ℕ} {u v : List ℤ} (hu : u.length = D) (hv : v.length = D) :
    dotInt u v = ∑ k : Fin D, u[k.val]?.getD 0 * v[k.val]?.getD 0 := by
  unfold dotInt
  have hlen : (List.zipWith (· * ·) u v).length = D := by simp [hu, hv]
  rw [← Fin.sum_univ_getElem (l := List.zipWith (· * ·) u v), ← Equiv.sum_comp (finCongr hlen.symm)]
  apply Finset.sum_congr rfl
  intro k _
  have hk1 : k.val < u.length := by omega
  have hk2 : k.val < v.length := by omega
  simp [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]

private lemma ellipsoid_g_round_err {D t : ℕ} (hD : 3 ≤ D) (htLe : t ≤ ellIters D)
    (M : List (List ℤ)) (v : List ℤ)
    (hMLen : M.length = D) (hMRow : ∀ row ∈ M, row.length = D)
    (hvLen : v.length = D) (hvB : ∀ k : Fin D, |v[k.val]?.getD 0| ≤ 1)
    {cStar : Fin D → ℝ} {x : Fin D → ℝ}
    (hAtPos : (listToMatR D (2 ^ ellScaleExp D) M).PosDef)
    (hAtBall : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (y - x) ⬝ᵥ ((listToMatR D (2 ^ ellScaleExp D) M)⁻¹ *ᵥ (y - x)) ≤ 1)
    (hAtUpper : ∀ u : Fin D → ℝ, u ⬝ᵥ ((listToMatR D (2 ^ ellScaleExp D) M) *ᵥ u) ≤
      ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) * (u ⬝ᵥ u))
    (hvRne : (fun k : Fin D => (v[k.val]?.getD 0 : ℝ)) ≠ 0) :
    let S := 2 ^ ellScaleExp D
    let At := listToMatR D S M
    let vR : Fin D → ℝ := fun k => (v[k.val]?.getD 0 : ℝ)
    let αExact := Real.sqrt (vR ⬝ᵥ (At *ᵥ vR))
    let gExact := (1 / αExact) • (At *ᵥ vR)
    let Mv := matVecInt M v
    let Q := dotInt v Mv
    let αInt := Nat.sqrt (Q.toNat * S)
    let gInt := Mv.map (fun val => divIntPos (val * (S : ℤ)) αInt)
    ((S / (4 * D * D) : ℕ) : ℤ) ≤ Q ∧
    0 < Q ∧
    0 < αInt ∧
    ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) ≤ (2 : ℝ) ^ (200 * D * D) ∧
    (∀ i : Fin D, |gExact i| ≤ (2 : ℝ) ^ (210 * D * D)) ∧
    (∀ i : Fin D, |(gInt[i.val]?.getD 0 : ℝ) / (S : ℝ) - gExact i| ≤ (2 : ℝ) ^ (220 * D * D) / (S : ℝ)) := by
  intro S At vR αExact gExact Mv Q αInt gInt
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  have hSnatPos : 0 < S := Nat.two_pow_pos _
  let ρ : ℝ := 1 / (2 * (D : ℝ))
  have hρPos : 0 < ρ := by dsimp only [ρ]; positivity
  have hvRnormGe1 : 1 ≤ vR ⬝ᵥ vR := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hvRne
    have hIntNe : v[k₀.val]?.getD 0 ≠ 0 := by intro h0; apply hk₀; simp [h0]
    have hsq1 : (1 : ℝ) ≤ (vR k₀) ^ 2 := by
      have h1 : (1 : ℤ) ≤ |v[k₀.val]?.getD 0| := Int.one_le_abs hIntNe
      have h1R : (1 : ℝ) ≤ |vR k₀| := by dsimp only [vR]; exact_mod_cast h1
      nlinarith [sq_abs (vR k₀)]
    calc (1 : ℝ) ≤ vR k₀ * vR k₀ := by linarith
      _ ≤ ∑ k : Fin D, vR k * vR k :=
          Finset.single_le_sum (fun k _ => mul_self_nonneg (vR k)) (Finset.mem_univ k₀)
  have hAtLower := posDef_ball_lower_bound hAtPos x cStar hρPos hAtBall
  have hQrealGe : ρ ^ 2 ≤ vR ⬝ᵥ (At *ᵥ vR) := by
    calc ρ ^ 2 = ρ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ρ ^ 2 * (vR ⬝ᵥ vR) := mul_le_mul_of_nonneg_left hvRnormGe1 (sq_nonneg ρ)
      _ ≤ vR ⬝ᵥ (At *ᵥ vR) := hAtLower vR
  have hαExactPos : 0 < αExact := Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hρPos) hQrealGe)
  have hαExactGe : ρ ≤ αExact := by
    calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq (le_of_lt hρPos)).symm
      _ ≤ Real.sqrt (vR ⬝ᵥ (At *ᵥ vR)) := Real.sqrt_le_sqrt hQrealGe
  -- Upper bound on `lamBound t`
  have hLamT : (2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t ≤ (2 : ℝ) ^ (200 * D * D) := by
    have h1 : (1 + 2 / (D : ℝ) ^ 2) ^ t ≤ Real.exp ((t : ℝ) * (2 / (D : ℝ) ^ 2)) := by
      calc (1 + 2 / (D : ℝ) ^ 2) ^ t
          ≤ (Real.exp (2 / (D : ℝ) ^ 2)) ^ t :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 / (D : ℝ) ^ 2)]) t
        _ = Real.exp ((t : ℝ) * (2 / (D : ℝ) ^ 2)) := (Real.exp_nat_mul _ t).symm
    have h2 : (t : ℝ) * (2 / (D : ℝ) ^ 2) ≤ 120 * (D : ℝ) ^ 2 := by
      have htR : (t : ℝ) ≤ 60 * (D : ℝ) ^ 4 := by exact_mod_cast htLe
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have hexp2 : Real.exp (120 * (D : ℝ) ^ 2) ≤ (2 : ℝ) ^ (180 * D * D) := by
      have he2 : Real.exp 2 ≤ (2 : ℝ) ^ 3 := by
        have : Real.exp 1 ≤ 2.72 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]; nlinarith [Real.exp_pos 1]
      have hpow : Real.exp (120 * (D : ℝ) ^ 2) = (Real.exp 2) ^ (60 * D * D) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow]
      calc (Real.exp 2) ^ (60 * D * D)
          ≤ ((2 : ℝ) ^ 3) ^ (60 * D * D) := pow_le_pow_left₀ (by positivity) he2 _
        _ = (2 : ℝ) ^ (180 * D * D) := by rw [← pow_mul]; congr 1; ring
    calc (2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t
        ≤ (2 : ℝ) ^ (6 * D * D) * Real.exp (120 * (D : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (Real.exp_le_exp.mpr h2)) (by positivity)
      _ ≤ (2 : ℝ) ^ (6 * D * D) * (2 : ℝ) ^ (180 * D * D) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ = (2 : ℝ) ^ (186 * D * D) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (200 * D * D) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hMvLen : Mv.length = D := by simp [Mv, matVecInt, hMLen]
  have hMvEq : ∀ i : Fin D, (Mv[i.val]?.getD 0 : ℝ) / (S : ℝ) = (At *ᵥ vR) i := by
    intro i
    have hi : i.val < M.length := by rw [hMLen]; exact i.isLt
    have hrowLen : (M[i.val]?.getD []).length = D := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact hMRow _ (List.getElem_mem hi)
    have hget : Mv[i.val]?.getD 0 = dotInt (M[i.val]?.getD []) v := by
      simp [Mv, matVecInt, List.getElem?_map, List.getElem?_eq_getElem hi]
    rw [hget, dotInt_eq_sum hrowLen hvLen, Int.cast_sum, Finset.sum_div]
    simp only [Matrix.mulVec, dotProduct, At, listToMatR, vR]
    apply Finset.sum_congr rfl; intro j _
    rw [Int.cast_mul]; ring
  have hQEq : (Q : ℝ) / (S : ℝ) = vR ⬝ᵥ (At *ᵥ vR) := by
    dsimp only [Q]
    rw [dotInt_eq_sum hvLen hMvLen, Int.cast_sum, Finset.sum_div]
    simp only [dotProduct]
    apply Finset.sum_congr rfl; intro i _
    rw [← hMvEq i, Int.cast_mul]; dsimp only [vR]; ring
  have hQgeMin : ((S / (4 * D * D) : ℕ) : ℤ) ≤ Q := by
    have h1 : (S : ℝ) / (4 * (D : ℝ) ^ 2) ≤ (Q : ℝ) := by
      have h2 : ρ ^ 2 * (S : ℝ) ≤ (Q : ℝ) := by
        have := (le_div_iff₀ hSpos).mp (hQEq ▸ hQrealGe); linarith
      have hρ2 : ρ ^ 2 * (S : ℝ) = (S : ℝ) / (4 * (D : ℝ) ^ 2) := by dsimp only [ρ]; ring
      linarith
    have hdiv : ((S / (4 * D * D) : ℕ) : ℝ) ≤ (S : ℝ) / (4 * (D : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : (S / (4 * D * D)) * (4 * D * D) ≤ S := Nat.div_mul_le_self S (4 * D * D)
      have hnatR : ((S / (4 * D * D) : ℕ) : ℝ) * (4 * (D : ℝ) * (D : ℝ)) ≤ (S : ℝ) := by exact_mod_cast hnat
      linarith
    have hleR : (((S / (4 * D * D) : ℕ) : ℤ) : ℝ) ≤ (Q : ℝ) := by rw [Int.cast_natCast]; exact le_trans hdiv h1
    exact_mod_cast hleR
  have hQposInt : 0 < Q := by
    have hQposR : (0 : ℝ) < (Q : ℝ) := by
      have := (lt_div_iff₀ hSpos).mp (hQEq ▸ lt_of_lt_of_le (sq_pos_of_pos hρPos) hQrealGe); linarith
    exact_mod_cast hQposR
  have hQtoNat : (Q.toNat : ℝ) = (Q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_lt hQposInt)
  have hαIntPos : 0 < αInt := Nat.sqrt_pos.mpr (Nat.mul_pos (by omega) hSnatPos)
  have hαReal : Real.sqrt ((Q.toNat * S : ℕ) : ℝ) = αExact * (S : ℝ) := by
    rw [Nat.cast_mul, hQtoNat]
    have hQS : (Q : ℝ) * (S : ℝ) = (vR ⬝ᵥ (At *ᵥ vR)) * (S : ℝ) ^ 2 := by
      rw [← hQEq]; field_simp [ne_of_gt hSpos]
    rw [hQS, Real.sqrt_mul (le_of_lt (lt_of_lt_of_le (sq_pos_of_pos hρPos) hQrealGe)),
      Real.sqrt_sq (le_of_lt hSpos)]
  have hαErr : |(αInt : ℝ) - αExact * (S : ℝ)| ≤ 1 := by
    have hlo : (αInt : ℝ) ^ 2 ≤ ((Q.toNat * S : ℕ) : ℝ) := by
      have := Nat.sqrt_le (Q.toNat * S); exact_mod_cast (by simpa [sq] using this : αInt ^ 2 ≤ Q.toNat * S)
    have hhi : ((Q.toNat * S : ℕ) : ℝ) < ((αInt : ℝ) + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (Q.toNat * S); exact_mod_cast (by simpa [sq] using this : Q.toNat * S < (αInt + 1) ^ 2)
    have hlo' : (αInt : ℝ) ≤ αExact * (S : ℝ) := by rw [← hαReal]; exact Real.le_sqrt_of_sq_le hlo
    have hhi' : αExact * (S : ℝ) < (αInt : ℝ) + 1 := by rw [← hαReal, Real.sqrt_lt' (by positivity)]; exact hhi
    rw [abs_le]; constructor <;> linarith
  have hαIntGe : (ρ / 2) * (S : ℝ) ≤ (αInt : ℝ) := by
    have h1 : 2 ≤ ρ * (S : ℝ) := by
      dsimp only [ρ, S, ellScaleExp]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hnat : 2 * (2 * D) ≤ 2 ^ (1000 * D * D) := by
        calc 2 * (2 * D) = 4 * D := by ring
          _ ≤ 4 * 2 ^ D := Nat.mul_le_mul_left 4 (le_of_lt Nat.lt_two_pow_self)
          _ = 2 ^ (D + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (1000 * D * D) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      exact_mod_cast hnat
    have h2 := (abs_le.mp hαErr).1
    nlinarith
  have hAtEntry : ∀ i j : Fin D, |At i j| ≤ (2 : ℝ) ^ (200 * D * D) := by
    intro i j
    have hdiag : ∀ k : Fin D, At k k ≤ (2 : ℝ) ^ (200 * D * D) := fun k => by
      have hu := hAtUpper (Pi.single k 1)
      have h1 : (Pi.single k (1 : ℝ)) ⬝ᵥ (At *ᵥ Pi.single k 1) = At k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2 : (Pi.single k (1 : ℝ)) ⬝ᵥ (Pi.single k 1) = 1 := by simp [dotProduct, Pi.single_apply]
      rw [h1, h2, mul_one] at hu; exact le_trans hu hLamT
    have hcs := posDef_cauchy_schwarz hAtPos (Pi.single i 1) (Pi.single j 1)
    have hij : (Pi.single i (1 : ℝ)) ⬝ᵥ (At *ᵥ Pi.single j 1) = At i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ (At *ᵥ Pi.single i 1) = At i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hjj : (Pi.single j (1 : ℝ)) ⬝ᵥ (At *ᵥ Pi.single j 1) = At j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hij, hii, hjj] at hcs
    have hjj0 : 0 ≤ At j j := hjj ▸ posDef_dot_nonneg hAtPos (Pi.single j 1)
    have hsq : (At i j) ^ 2 ≤ ((2 : ℝ) ^ (200 * D * D)) ^ 2 := by
      calc (At i j) ^ 2 ≤ At i i * At j j := hcs
        _ ≤ (2 : ℝ) ^ (200 * D * D) * (2 : ℝ) ^ (200 * D * D) :=
            mul_le_mul (hdiag i) (hdiag j) hjj0 (by positivity)
        _ = ((2 : ℝ) ^ (200 * D * D)) ^ 2 := (sq _).symm
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  have hAvBound : ∀ i : Fin D, |(At *ᵥ vR) i| ≤ (D : ℝ) * (2 : ℝ) ^ (200 * D * D) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin D, At i j * vR j|
        ≤ ∑ j : Fin D, |At i j * vR j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin D, (2 : ℝ) ^ (200 * D * D) := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have h2 : |vR j| ≤ 1 := by dsimp only [vR]; exact_mod_cast hvB j
          nlinarith [hAtEntry i j, abs_nonneg (At i j)]
      _ = (D : ℝ) * (2 : ℝ) ^ (200 * D * D) := by simp
  have hgExactBound : ∀ i : Fin D, |gExact i| ≤ (2 : ℝ) ^ (210 * D * D) := by
    intro i
    dsimp only [gExact]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hαExactPos]
    have hinv : αExact⁻¹ ≤ 2 * (D : ℝ) := by
      rw [inv_le_comm₀ hαExactPos (by positivity)]; simpa [ρ] using hαExactGe
    have hD2 : 2 * (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ (10 * D * D) := by
      have hnatR : (2 : ℝ) * (D : ℝ) * (D : ℝ) ≤ (2 : ℝ) ^ (10 * D * D) := by
        exact_mod_cast (nat_ell_bounds hD).1
      linarith [show 2 * (D : ℝ) ^ 2 = 2 * (D : ℝ) * (D : ℝ) by ring]
    calc αExact⁻¹ * |(At *ᵥ vR) i|
        ≤ (2 * (D : ℝ)) * ((D : ℝ) * (2 : ℝ) ^ (200 * D * D)) :=
          mul_le_mul hinv (hAvBound i) (abs_nonneg _) (by positivity)
      _ = (2 * (D : ℝ) ^ 2) * (2 : ℝ) ^ (200 * D * D) := by ring
      _ ≤ (2 : ℝ) ^ (10 * D * D) * (2 : ℝ) ^ (200 * D * D) :=
          mul_le_mul_of_nonneg_right hD2 (by positivity)
      _ = (2 : ℝ) ^ (210 * D * D) := by rw [← pow_add]; congr 1; ring
  have hgErr : ∀ i : Fin D, |(gInt[i.val]?.getD 0 : ℝ) / (S : ℝ) - gExact i| ≤ (2 : ℝ) ^ (220 * D * D) / (S : ℝ) := by
    intro i
    have hi : i.val < Mv.length := by rw [hMvLen]; exact i.isLt
    have hget : gInt[i.val]?.getD 0 = divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt := by
      simp [gInt, List.getElem?_map, List.getElem?_eq_getElem hi]
    rw [hget]
    have hdiv := divIntPos_err (Mv[i.val]?.getD 0 * (S : ℤ)) hαIntPos
    have hAvI : ((Mv[i.val]?.getD 0 * (S : ℤ) : ℤ) : ℝ) = (At *ᵥ vR) i * (S : ℝ) ^ 2 := by
      rw [Int.cast_mul, Int.cast_natCast, ← hMvEq i]; field_simp [ne_of_gt hSpos]
    rw [hAvI] at hdiv
    have hαIntPosR : (0 : ℝ) < (αInt : ℝ) := by exact_mod_cast hαIntPos
    have hdiff1 : |(divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt : ℝ) / (S : ℝ) -
        (At *ᵥ vR) i * (S : ℝ) / (αInt : ℝ)| ≤ 1 / (S : ℝ) := by
      have : (divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt : ℝ) / (S : ℝ) -
          (At *ᵥ vR) i * (S : ℝ) / (αInt : ℝ) =
          ((divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt : ℝ) -
            (At *ᵥ vR) i * (S : ℝ) ^ 2 / (αInt : ℝ)) / (S : ℝ) := by
        field_simp [ne_of_gt hSpos, ne_of_gt hαIntPosR]
      rw [this, abs_div, abs_of_pos hSpos]
      exact div_le_div_of_nonneg_right hdiv (le_of_lt hSpos)
    have hdiff2 : |(At *ᵥ vR) i * (S : ℝ) / (αInt : ℝ) - gExact i| ≤
        8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D) / (S : ℝ) := by
      have heq : (At *ᵥ vR) i * (S : ℝ) / (αInt : ℝ) - gExact i =
          (At *ᵥ vR) i * (αExact * (S : ℝ) - (αInt : ℝ)) / (αExact * (αInt : ℝ)) := by
        dsimp only [gExact]; simp only [Pi.smul_apply, smul_eq_mul, one_div]
        field_simp [ne_of_gt hαIntPosR, ne_of_gt hαExactPos]
      rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hαExactPos hαIntPosR)]
      have hnum : |(At *ᵥ vR) i| * |αExact * (S : ℝ) - (αInt : ℝ)| ≤ (D : ℝ) * (2 : ℝ) ^ (200 * D * D) := by
        rw [abs_sub_comm]
        calc |(At *ᵥ vR) i| * |(αInt : ℝ) - αExact * (S : ℝ)|
            ≤ ((D : ℝ) * (2 : ℝ) ^ (200 * D * D)) * 1 := mul_le_mul (hAvBound i) hαErr (abs_nonneg _) (by positivity)
          _ = (D : ℝ) * (2 : ℝ) ^ (200 * D * D) := mul_one _
      have hden : (S : ℝ) / (8 * (D : ℝ) ^ 2) ≤ αExact * (αInt : ℝ) := by
        have h := mul_le_mul hαExactGe hαIntGe (by positivity) (le_of_lt hαExactPos)
        have hρEq : ρ * ((ρ / 2) * (S : ℝ)) = (S : ℝ) / (8 * (D : ℝ) ^ 2) := by dsimp only [ρ]; ring
        linarith
      calc |(At *ᵥ vR) i| * |αExact * (S : ℝ) - (αInt : ℝ)| / (αExact * (αInt : ℝ))
          ≤ ((D : ℝ) * (2 : ℝ) ^ (200 * D * D)) / ((S : ℝ) / (8 * (D : ℝ) ^ 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D) / (S : ℝ) := by
            field_simp [ne_of_gt hSpos]
    have htri := abs_sub_le ((divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt : ℝ) / (S : ℝ))
      ((At *ᵥ vR) i * (S : ℝ) / (αInt : ℝ)) (gExact i)
    have hD3 : 1 + 8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D) ≤ (2 : ℝ) ^ (220 * D * D) := by
      have h1R : 1 + 8 * (D : ℝ) ^ 3 ≤ (2 : ℝ) ^ (20 * D * D) := by
        exact_mod_cast (nat_ell_bounds hD).2.1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (200 * D * D) := one_le_pow₀ (by norm_num)
      calc 1 + 8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D)
          ≤ (1 + 8 * (D : ℝ) ^ 3) * (2 : ℝ) ^ (200 * D * D) := by nlinarith [pow_nonneg (show (0:ℝ) ≤ (D:ℝ) by positivity) 3]
        _ ≤ (2 : ℝ) ^ (20 * D * D) * (2 : ℝ) ^ (200 * D * D) := mul_le_mul_of_nonneg_right h1R (by positivity)
        _ = (2 : ℝ) ^ (220 * D * D) := by rw [← pow_add]; congr 1; ring
    calc |(divIntPos (Mv[i.val]?.getD 0 * (S : ℤ)) αInt : ℝ) / (S : ℝ) - gExact i|
        ≤ 1 / (S : ℝ) + 8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D) / (S : ℝ) := by linarith
      _ = (1 + 8 * (D : ℝ) ^ 3 * (2 : ℝ) ^ (200 * D * D)) / (S : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (220 * D * D) / (S : ℝ) := div_le_div_of_nonneg_right hD3 (le_of_lt hSpos)
  exact ⟨hQgeMin, hQposInt, hαIntPos, hLamT, hgExactBound, hgErr⟩

private lemma ellipsoid_step_matrix_err {D : ℕ} (hD : 3 ≤ D)
    (X : List ℤ) (M : List (List ℤ)) (v : List ℤ)
    (hXlen : X.length = D) (hMlen : M.length = D)
    (hMsymm : ∀ i j : Fin D, (M[i.val]?.getD [])[j.val]?.getD 0 = (M[j.val]?.getD [])[i.val]?.getD 0)
    (hgExactBound : ∀ i : Fin D,
      |((1 / Real.sqrt ((fun k : Fin D => (v[k.val]?.getD 0 : ℝ)) ⬝ᵥ
          ((listToMatR D (2 ^ ellScaleExp D) M) *ᵥ (fun k : Fin D => (v[k.val]?.getD 0 : ℝ))))) •
        ((listToMatR D (2 ^ ellScaleExp D) M) *ᵥ (fun k : Fin D => (v[k.val]?.getD 0 : ℝ)))) i| ≤
        (2 : ℝ) ^ (210 * D * D))
    (hgErr : ∀ i : Fin D,
      |(((matVecInt M v).map (fun val => divIntPos (val * ((2 ^ ellScaleExp D : ℕ) : ℤ))
          (Nat.sqrt ((dotInt v (matVecInt M v)).toNat * 2 ^ ellScaleExp D))))[i.val]?.getD 0 : ℝ) /
        ((2 ^ ellScaleExp D : ℕ) : ℝ) -
        ((1 / Real.sqrt ((fun k : Fin D => (v[k.val]?.getD 0 : ℝ)) ⬝ᵥ
          ((listToMatR D (2 ^ ellScaleExp D) M) *ᵥ (fun k : Fin D => (v[k.val]?.getD 0 : ℝ))))) •
        ((listToMatR D (2 ^ ellScaleExp D) M) *ᵥ (fun k : Fin D => (v[k.val]?.getD 0 : ℝ)))) i| ≤
        (2 : ℝ) ^ (220 * D * D) / ((2 ^ ellScaleExp D : ℕ) : ℝ)) :
    let S := 2 ^ ellScaleExp D
    let xt := listToVecR D S X
    let At := listToMatR D S M
    let vR : Fin D → ℝ := fun k => (v[k.val]?.getD 0 : ℝ)
    let gExact := (1 / Real.sqrt (vR ⬝ᵥ (At *ᵥ vR))) • (At *ᵥ vR)
    let xExact := xt + (1 / ((D : ℝ) + 1)) • gExact
    let AExact := ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) • (At - (2 / ((D : ℝ) + 1)) • Matrix.of (fun i j => gExact i * gExact j))
    let Mv := matVecInt M v
    let αInt := Nat.sqrt ((dotInt v Mv).toNat * S)
    let gInt : List ℤ := Mv.map (fun val => divIntPos (val * (S : ℤ)) αInt)
    let X' : List ℤ := List.zipWith (fun xi gi => xi + divIntPos gi (D + 1)) X gInt
    let c1 : ℤ := ((12 * D * D + 1 : ℕ) : ℤ) * ((D * D : ℕ) : ℤ)
    let den : ℕ := 12 * D * D * (D * D - 1) * (D + 1) * S
    let M' : List (List ℤ) :=
      (List.range D).map (fun i =>
        let row := M[i]?.getD []
        let gi := gInt[i]?.getD 0
        (List.range D).map (fun j =>
          let mij := row[j]?.getD 0
          let gj := gInt[j]?.getD 0
          let num := c1 * ((((D + 1) * S : ℕ) : ℤ) * mij - 2 * gi * gj)
          divIntPos num den))
    (listToMatR D S M').IsHermitian ∧
    (∀ i : Fin D, |listToVecR D S X' i - xExact i| ≤ (2 : ℝ) ^ (225 * D * D) / (S : ℝ)) ∧
    (∀ i j : Fin D, |listToMatR D S M' i j - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j| ≤
      (2 : ℝ) ^ (450 * D * D) / (S : ℝ)) := by
  intro S xt At vR gExact xExact AExact Mv αInt gInt X' c1 den M'
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  have hMvLen : Mv.length = D := by simp [Mv, matVecInt, hMlen]
  let xNext := listToVecR D S X'
  let ANext := listToMatR D S M'
  have hAnH : ANext.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, ANext, listToMatR, M', List.getElem?_map,
      List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    congr 2; rw [hMsymm j i]; ring
  have hErrX : ∀ i : Fin D, |xNext i - xExact i| ≤ (2 : ℝ) ^ (225 * D * D) / (S : ℝ) := by
    intro i
    have hiX : i.val < X.length := by rw [hXlen]; exact i.isLt
    have hiG : i.val < gInt.length := by simp [gInt, hMvLen, i.isLt]
    have hget : X'[i.val]?.getD 0 = X[i.val]?.getD 0 + divIntPos (gInt[i.val]?.getD 0) (D + 1) := by
      simp [X', List.getElem?_eq_getElem hiX, List.getElem?_eq_getElem hiG,
        List.getElem?_eq_getElem (by simp [hiX, hiG] : i.val < (List.zipWith _ X gInt).length)]
    have h1 : xNext i - xExact i =
        ((divIntPos (gInt[i.val]?.getD 0) (D + 1) : ℝ) - (gInt[i.val]?.getD 0 : ℝ) / ((D : ℝ) + 1)) / (S : ℝ) +
        ((gInt[i.val]?.getD 0 : ℝ) / (S : ℝ) - gExact i) / ((D : ℝ) + 1) := by
      dsimp only [xNext, xExact, xt]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div, listToVecR]
      rw [hget, Int.cast_add]
      field_simp [ne_of_gt hSpos, show (D : ℝ) + 1 ≠ 0 by linarith]
      ring
    rw [h1]
    have ha : |((divIntPos (gInt[i.val]?.getD 0) (D + 1) : ℝ) - (gInt[i.val]?.getD 0 : ℝ) / ((D : ℝ) + 1)) / (S : ℝ)| ≤
        1 / (S : ℝ) := by
      rw [abs_div, abs_of_pos hSpos]
      have hd := divIntPos_err (gInt[i.val]?.getD 0) (Nat.succ_pos D)
      exact div_le_div_of_nonneg_right (by simpa using hd) (le_of_lt hSpos)
    have hb : |((gInt[i.val]?.getD 0 : ℝ) / (S : ℝ) - gExact i) / ((D : ℝ) + 1)| ≤
        (2 : ℝ) ^ (220 * D * D) / (S : ℝ) := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (D : ℝ) + 1)]
      exact le_trans (div_le_self (abs_nonneg _) (by linarith)) (hgErr i)
    have hc : (1 : ℝ) + (2 : ℝ) ^ (220 * D * D) ≤ (2 : ℝ) ^ (225 * D * D) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (220 * D * D) := one_le_pow₀ (by norm_num)
      have h3 : 2 * (2 : ℝ) ^ (220 * D * D) ≤ (2 : ℝ) ^ (225 * D * D) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (mul_sq_add_le hD (by decide))
      linarith
    calc |((divIntPos (gInt[i.val]?.getD 0) (D + 1) : ℝ) - (gInt[i.val]?.getD 0 : ℝ) / ((D : ℝ) + 1)) / (S : ℝ) +
          ((gInt[i.val]?.getD 0 : ℝ) / (S : ℝ) - gExact i) / ((D : ℝ) + 1)|
        ≤ 1 / (S : ℝ) + (2 : ℝ) ^ (220 * D * D) / (S : ℝ) := le_trans (abs_add_le _ _) (add_le_add ha hb)
      _ = (1 + (2 : ℝ) ^ (220 * D * D)) / (S : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (225 * D * D) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hSpos)
  have hDenPos : 0 < den := by
    dsimp only [den]
    have hD2 : 9 ≤ D * D := Nat.mul_le_mul hD hD
    have h1 : 0 < D * D - 1 := by omega
    have hS0 : 0 < S := Nat.two_pow_pos _
    positivity
  have hErrA : ∀ i j : Fin D,
      |ANext i j - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j| ≤ (2 : ℝ) ^ (450 * D * D) / (S : ℝ) := by
    intro i j
    have hget : (M'[i.val]?.getD [])[j.val]?.getD 0 =
        divIntPos (c1 * ((((D + 1) * S : ℕ) : ℤ) * ((M[i.val]?.getD [])[j.val]?.getD 0) -
          2 * (gInt[i.val]?.getD 0) * (gInt[j.val]?.getD 0))) den := by
      simp [M', i.isLt, j.isLt]
    set giR : ℝ := (gInt[i.val]?.getD 0 : ℝ) / (S : ℝ)
    set gjR : ℝ := (gInt[j.val]?.getD 0 : ℝ) / (S : ℝ)
    have hgiB : |giR| ≤ (2 : ℝ) ^ (211 * D * D) := by
      have h1 : |giR| ≤ |gExact i| + |giR - gExact i| := by
        have := abs_add_le (gExact i) (giR - gExact i); simpa using this
      have h2 : (2 : ℝ) ^ (220 * D * D) / (S : ℝ) ≤ 1 := by
        rw [div_le_one hSpos]
        dsimp only [S, ellScaleExp]
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
      have h3 : (2 : ℝ) ^ (210 * D * D) + 1 ≤ (2 : ℝ) ^ (211 * D * D) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (210 * D * D) := one_le_pow₀ (by norm_num)
        have hlexp : 210 * D * D + 1 ≤ 211 * D * D := mul_sq_add_le hD (by decide)
        have : 2 * (2 : ℝ) ^ (210 * D * D) ≤ (2 : ℝ) ^ (211 * D * D) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hlexp
        linarith
      linarith [hgExactBound i, hgErr i]
    let num := c1 * ((((D + 1) * S : ℕ) : ℤ) * ((M[i.val]?.getD [])[j.val]?.getD 0) -
      2 * (gInt[i.val]?.getD 0) * (gInt[j.val]?.getD 0))
    have hdivErr : |(divIntPos num den : ℝ) / (S : ℝ) - (num : ℝ) / ((den : ℝ) * (S : ℝ))| ≤ 1 / (S : ℝ) := by
      have h1 := divIntPos_err num hDenPos
      have heq : (divIntPos num den : ℝ) / (S : ℝ) - (num : ℝ) / ((den : ℝ) * (S : ℝ)) =
          ((divIntPos num den : ℝ) - (num : ℝ) / (den : ℝ)) / (S : ℝ) := by
        field_simp [ne_of_gt hSpos, ne_of_gt (by exact_mod_cast hDenPos : (0 : ℝ) < den)]
      rw [heq, abs_div, abs_of_pos hSpos]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hSpos)
    have hDenCast : (den : ℝ) = 12 * (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 - 1) * ((D : ℝ) + 1) * (S : ℝ) := by
      have hsub : ((D * D - 1 : ℕ) : ℝ) = (D : ℝ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ D * D)]; push_cast; ring
      dsimp only [den]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hsub]
      push_cast; ring
    have hAlgDiff : (num : ℝ) / ((den : ℝ) * (S : ℝ)) - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j =
        (1 + 1 / (12 * (D : ℝ) ^ 2)) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (2 / ((D : ℝ) + 1)) *
          (gExact i * gExact j - giR * gjR) := by
      dsimp only [num, c1, AExact, At]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul, listToMatR]
      rw [hDenCast]
      have hgiEq : (gInt[i.val]?.getD 0 : ℝ) = giR * (S : ℝ) := by dsimp only [giR]; field_simp [ne_of_gt hSpos]
      have hgjEq : (gInt[j.val]?.getD 0 : ℝ) = gjR * (S : ℝ) := by dsimp only [gjR]; field_simp [ne_of_gt hSpos]
      push_cast
      rw [hgiEq, hgjEq]
      have hD2m1 : (D : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have hD1 : (D : ℝ) + 1 ≠ 0 := by linarith
      field_simp [ne_of_gt hSpos, ne_of_gt hDpos, hD2m1, hD1]; ring
    have hggDiff : |gExact i * gExact j - giR * gjR| ≤ (2 : ℝ) ^ (435 * D * D) / (S : ℝ) := by
      have hsplit : gExact i * gExact j - giR * gjR =
          (gExact i - giR) * gExact j + giR * (gExact j - gjR) := by ring
      rw [hsplit]
      have ha : |(gExact i - giR) * gExact j| ≤ (2 : ℝ) ^ (430 * D * D) / (S : ℝ) := by
        rw [abs_mul, abs_sub_comm]
        calc |giR - gExact i| * |gExact j|
            ≤ ((2 : ℝ) ^ (220 * D * D) / (S : ℝ)) * (2 : ℝ) ^ (210 * D * D) :=
              mul_le_mul (hgErr i) (hgExactBound j) (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (430 * D * D) / (S : ℝ) := by rw [div_mul_eq_mul_div, ← pow_add]; congr 2; ring
      have hb : |giR * (gExact j - gjR)| ≤ (2 : ℝ) ^ (431 * D * D) / (S : ℝ) := by
        rw [abs_mul, abs_sub_comm (gExact j)]
        calc |giR| * |gjR - gExact j|
            ≤ (2 : ℝ) ^ (211 * D * D) * ((2 : ℝ) ^ (220 * D * D) / (S : ℝ)) :=
              mul_le_mul hgiB (hgErr j) (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (431 * D * D) / (S : ℝ) := by rw [mul_div_assoc', ← pow_add]; congr 2; ring
      have hc : (2 : ℝ) ^ (430 * D * D) + (2 : ℝ) ^ (431 * D * D) ≤ (2 : ℝ) ^ (435 * D * D) := by
        have h1 : (2 : ℝ) ^ (430 * D * D) ≤ (2 : ℝ) ^ (431 * D * D) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
        have h2 : 2 * (2 : ℝ) ^ (431 * D * D) ≤ (2 : ℝ) ^ (435 * D * D) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (mul_sq_add_le hD (by decide))
        linarith
      calc |(gExact i - giR) * gExact j + giR * (gExact j - gjR)|
          ≤ (2 : ℝ) ^ (430 * D * D) / (S : ℝ) + (2 : ℝ) ^ (431 * D * D) / (S : ℝ) :=
            le_trans (abs_add_le _ _) (add_le_add ha hb)
        _ = ((2 : ℝ) ^ (430 * D * D) + (2 : ℝ) ^ (431 * D * D)) / (S : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ (435 * D * D) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hSpos)
    have hFacLe2 : (1 + 1 / (12 * (D : ℝ) ^ 2)) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (2 / ((D : ℝ) + 1)) ≤ 2 := by
      have hD2ge9 : (9 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      have h1 : 1 + 1 / (12 * (D : ℝ) ^ 2) ≤ 2 := by
        have : 1 / (12 * (D : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have h2 : (D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3 : 2 / ((D : ℝ) + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h12 : (1 + 1 / (12 * (D : ℝ) ^ 2)) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ≤ 4 := by
        calc (1 + 1 / (12 * (D : ℝ) ^ 2)) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1))
            ≤ 2 * 2 := mul_le_mul h1 h2 (div_nonneg (by positivity) (by linarith)) (by norm_num)
          _ = 4 := by norm_num
      calc (1 + 1 / (12 * (D : ℝ) ^ 2)) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (2 / ((D : ℝ) + 1))
          ≤ 4 * (1 / 2) := mul_le_mul h12 h3 (by positivity) (by norm_num)
        _ = 2 := by norm_num
    have hANextEq : ANext i j = (divIntPos num den : ℝ) / (S : ℝ) := by dsimp only [ANext, listToMatR]; rw [hget]
    rw [hANextEq]
    have htri := abs_sub_le ((divIntPos num den : ℝ) / (S : ℝ)) ((num : ℝ) / ((den : ℝ) * (S : ℝ)))
      ((1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j)
    have h2nd : |(num : ℝ) / ((den : ℝ) * (S : ℝ)) - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j| ≤
        2 * ((2 : ℝ) ^ (435 * D * D) / (S : ℝ)) := by
      have hD2m1Pos : (0 : ℝ) < (D : ℝ) ^ 2 - 1 := by nlinarith
      rw [hAlgDiff, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hFacLe2 hggDiff (abs_nonneg _) (by norm_num)
    have hfin : 1 + 2 * (2 : ℝ) ^ (435 * D * D) ≤ (2 : ℝ) ^ (450 * D * D) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (435 * D * D) := one_le_pow₀ (by norm_num)
      have h2 : 4 * (2 : ℝ) ^ (435 * D * D) ≤ (2 : ℝ) ^ (450 * D * D) := by
        rw [mul_comm, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (mul_sq_add_le hD (by decide))
      linarith
    calc |(divIntPos num den : ℝ) / (S : ℝ) - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j|
        ≤ 1 / (S : ℝ) + 2 * ((2 : ℝ) ^ (435 * D * D) / (S : ℝ)) := by linarith
      _ = (1 + 2 * (2 : ℝ) ^ (435 * D * D)) / (S : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (450 * D * D) / (S : ℝ) := div_le_div_of_nonneg_right hfin (le_of_lt hSpos)
  exact ⟨hAnH, hErrX, hErrA⟩

private lemma ellipsoid_step_round_ok {D t : ℕ} (hD : 3 ≤ D) (htLe : t ≤ ellIters D)
    (V : List (List ℤ))
    (hVlen : ∀ v ∈ V, v.length = D)
    (hVbound : ∀ v ∈ V, ∀ k : Fin D, |v[k.val]?.getD 0| ≤ 1)
    {cStar : Fin D → ℝ}
    (hBall0 : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (∀ v ∈ V, 0 < ∑ k : Fin D, y k * (v[k.val]?.getD 0 : ℝ)) ∧
      (∑ k : Fin D, (y k) ^ 2 ≤ ((2 : ℝ) ^ (3 * D * D)) ^ 2))
    (st : List ℤ × List (List ℤ))
    (hXlen : st.1.length = D) (hMlen : st.2.length = D) (hMrow : ∀ row ∈ st.2, row.length = D)
    (hMsymm : ∀ i j : Fin D, (st.2[i.val]?.getD [])[j.val]?.getD 0 = (st.2[j.val]?.getD [])[i.val]?.getD 0)
    (hNotSep : ¬ ∀ v ∈ V, 0 < dotInt st.1 v)
    (hAtPos : (listToMatR D (2 ^ ellScaleExp D) st.2).PosDef)
    (hAtBall : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (y - listToVecR D (2 ^ ellScaleExp D) st.1) ⬝ᵥ
        ((listToMatR D (2 ^ ellScaleExp D) st.2)⁻¹ *ᵥ (y - listToVecR D (2 ^ ellScaleExp D) st.1)) ≤ 1)
    (hAtUpper : ∀ u : Fin D → ℝ, u ⬝ᵥ ((listToMatR D (2 ^ ellScaleExp D) st.2) *ᵥ u) ≤
      ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) * (u ⬝ᵥ u))
    (hAtDet : (listToMatR D (2 ^ ellScaleExp D) st.2).det ≤
      Real.exp (-(t : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D) :
    let S := 2 ^ ellScaleExp D
    let Mcap := 2 ^ ellCapExp D
    let st' := ellipsoidStepInt D S Mcap V st
    let x' := listToVecR D S st'.1
    let A' := listToMatR D S st'.2
    A'.PosDef ∧
    (∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (y - x') ⬝ᵥ (A'⁻¹ *ᵥ (y - x')) ≤ 1) ∧
    (∀ u : Fin D → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤ ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1)) * (u ⬝ᵥ u)) ∧
    A'.det ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D := by
  intro S Mcap st' _ _
  have hDreal : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  let ρ : ℝ := 1 / (2 * (D : ℝ))
  have hρPos : 0 < ρ := by dsimp only [ρ]; positivity
  set xt := listToVecR D S st.1
  set At := listToMatR D S st.2
  have hViolsNe : V.filter (fun w => decide (dotInt st.1 w ≤ 0)) ≠ [] := by
    intro hemp; apply hNotSep; intro v hv
    have := List.filter_eq_nil_iff.mp hemp v hv
    simp only [decide_eq_true_eq, not_le] at this; exact this
  obtain ⟨v, vs, hViolsEq⟩ : ∃ v vs, V.filter (fun w => decide (dotInt st.1 w ≤ 0)) = v :: vs :=
    List.exists_cons_of_ne_nil hViolsNe
  have hvMem : v ∈ V := (List.mem_filter.mp (hViolsEq ▸ List.mem_cons_self ..)).1
  have hvViol : dotInt st.1 v ≤ 0 := by
    have := (List.mem_filter.mp (hViolsEq ▸ List.mem_cons_self ..)).2; simpa using this
  have hvLen : v.length = D := hVlen v hvMem
  let vR : Fin D → ℝ := fun k => (v[k.val]?.getD 0 : ℝ)
  have hvRne : vR ≠ 0 := by
    intro h0
    have hballC := (hBall0 cStar (by simp)).1 v hvMem
    have hzero : ∑ k : Fin D, cStar k * (v[k.val]?.getD 0 : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      have hk := congrFun h0 k; dsimp only [vR] at hk; simp [hk]
    linarith
  have hxtViol : xt ⬝ᵥ vR ≤ 0 := by
    have hdot := dotInt_eq_sum hXlen hvLen
    have heq : xt ⬝ᵥ vR = (dotInt st.1 v : ℝ) / (S : ℝ) := by
      rw [hdot, Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro k _
      simp only [xt, listToVecR, vR, Int.cast_mul]; ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hvViol) (le_of_lt hSpos)
  obtain ⟨hαExactPos, hA'Pos, hA'Det, hA'Cont, hA'Upper⟩ :=
    posDef_ellipsoid_exact_step hD hAtPos xt vR hvRne hxtViol
  set αExact := Real.sqrt (vR ⬝ᵥ (At *ᵥ vR))
  set gExact := (1 / αExact) • (At *ᵥ vR)
  set xExact := xt + (1 / ((D : ℝ) + 1)) • gExact
  set AExact := ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) • (At - (2 / ((D : ℝ) + 1)) • Matrix.of (fun i j => gExact i * gExact j))
  obtain ⟨hQgeMin, hQposInt, hαIntPos, hLamT, hgExactBound, hgErr⟩ :=
    ellipsoid_g_round_err hD htLe st.2 v hMlen hMrow hvLen (hVbound v hvMem) hAtPos hAtBall hAtUpper hvRne
  let Mv := matVecInt st.2 v
  let Q := dotInt v Mv
  let αInt := Nat.sqrt (Q.toNat * S)
  let gInt : List ℤ := Mv.map (fun val => divIntPos (val * (S : ℤ)) αInt)
  let X' : List ℤ := List.zipWith (fun xi gi => xi + divIntPos gi (D + 1)) st.1 gInt
  let c1 : ℤ := ((12 * D * D + 1 : ℕ) : ℤ) * ((D * D : ℕ) : ℤ)
  let den : ℕ := 12 * D * D * (D * D - 1) * (D + 1) * S
  let M' : List (List ℤ) :=
    (List.range D).map (fun i =>
      let row := st.2[i]?.getD []
      let gi := gInt[i]?.getD 0
      (List.range D).map (fun j =>
        let mij := row[j]?.getD 0
        let gj := gInt[j]?.getD 0
        let num := c1 * ((((D + 1) * S : ℕ) : ℤ) * mij - 2 * gi * gj)
        divIntPos num den))
  let xNext := listToVecR D S X'
  let ANext := listToMatR D S M'
  have hMvLen : Mv.length = D := by simp [Mv, matVecInt, hMlen]
  obtain ⟨hAnH, hErrX, hErrA⟩ :=
    ellipsoid_step_matrix_err hD st.1 st.2 v hXlen hMlen hMsymm hgExactBound hgErr
  change ANext.IsHermitian at hAnH
  change ∀ i : Fin D, |xNext i - xExact i| ≤ (2 : ℝ) ^ (225 * D * D) / (S : ℝ) at hErrX
  change ∀ i j : Fin D, |ANext i j - (1 + 1 / (12 * (D : ℝ) ^ 2)) * AExact i j| ≤
    (2 : ℝ) ^ (450 * D * D) / (S : ℝ) at hErrA
  -- Apply `ellipsoid_perturbation_step`
  have hBall' : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ ρ ^ 2) →
      (y - xExact) ⬝ᵥ (AExact⁻¹ *ᵥ (y - xExact)) ≤ 1 := fun y hy =>
    hA'Cont y (hAtBall y hy) (le_of_lt ((hBall0 y hy).1 v hvMem))
  have hSmallA : (D : ℝ) * ((2 : ℝ) ^ (450 * D * D) / (S : ℝ)) ≤ (1 / (24 * (D : ℝ) ^ 2)) * ρ ^ 2 := by
    dsimp only [ρ, S, ellScaleExp]
    have h1 : 96 * (D : ℝ) ^ 5 * (2 : ℝ) ^ (450 * D * D) ≤ (2 : ℝ) ^ (1000 * D * D) := by
      have hdR : 96 * (D : ℝ) ^ 5 ≤ (2 : ℝ) ^ (550 * D * D) := by exact_mod_cast (nat_ell_bounds hD).2.2.1
      calc 96 * (D : ℝ) ^ 5 * (2 : ℝ) ^ (450 * D * D)
          ≤ (2 : ℝ) ^ (550 * D * D) * (2 : ℝ) ^ (450 * D * D) := mul_le_mul_of_nonneg_right hdR (by positivity)
        _ = (2 : ℝ) ^ (1000 * D * D) := by rw [← pow_add]; congr 1; ring
    have hrhs : (1 / (24 * (D : ℝ) ^ 2)) * (1 / (2 * (D : ℝ))) ^ 2 = 1 / (96 * (D : ℝ) ^ 4) := by ring
    rw [hrhs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : ((2 ^ (1000 * D * D) : ℕ) : ℝ) = (2 : ℝ) ^ (1000 * D * D) := by push_cast; rfl
    rw [hpow, one_mul]
    linarith [show (D : ℝ) * (2 : ℝ) ^ (450 * D * D) * (96 * (D : ℝ) ^ 4) = 96 * (D : ℝ) ^ 5 * (2 : ℝ) ^ (450 * D * D) by ring]
  have hSmallX : (D : ℝ) * ((2 : ℝ) ^ (225 * D * D) / (S : ℝ)) ≤ (1 / (100 * (D : ℝ) ^ 2)) * ρ := by
    dsimp only [ρ, S, ellScaleExp]
    have h1 : 200 * (D : ℝ) ^ 4 * (2 : ℝ) ^ (225 * D * D) ≤ (2 : ℝ) ^ (1000 * D * D) := by
      have hdR : 200 * (D : ℝ) ^ 4 ≤ (2 : ℝ) ^ (775 * D * D) := by exact_mod_cast (nat_ell_bounds hD).2.2.2.1
      calc 200 * (D : ℝ) ^ 4 * (2 : ℝ) ^ (225 * D * D)
          ≤ (2 : ℝ) ^ (775 * D * D) * (2 : ℝ) ^ (225 * D * D) := mul_le_mul_of_nonneg_right hdR (by positivity)
        _ = (2 : ℝ) ^ (1000 * D * D) := by rw [← pow_add]; congr 1; ring
    have hrhs : (1 / (100 * (D : ℝ) ^ 2)) * (1 / (2 * (D : ℝ))) = 1 / (200 * (D : ℝ) ^ 3) := by ring
    rw [hrhs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : ((2 ^ (1000 * D * D) : ℕ) : ℝ) = (2 : ℝ) ^ (1000 * D * D) := by push_cast; rfl
    rw [hpow, one_mul]
    linarith [show (D : ℝ) * (2 : ℝ) ^ (225 * D * D) * (200 * (D : ℝ) ^ 3) = 200 * (D : ℝ) ^ 4 * (2 : ℝ) ^ (225 * D * D) by ring]
  obtain ⟨hAnPos, _, hAnLoewHi, hAnCont, hAnDet⟩ :=
    ellipsoid_perturbation_step hD hA'Pos hAnH xExact xNext cStar hρPos (by positivity) (by positivity)
      hBall' hErrX hErrA hSmallA hSmallX
  have hAnUpper : ∀ u : Fin D → ℝ, u ⬝ᵥ (ANext *ᵥ u) ≤
      ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1)) * (u ⬝ᵥ u) := by
    intro u
    have hcoef := ellipsoid_upper_coef_le hD
    have hAtu0 : 0 ≤ u ⬝ᵥ (At *ᵥ u) := posDef_dot_nonneg hAtPos u
    calc u ⬝ᵥ (ANext *ᵥ u)
        ≤ (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) * (((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) * (u ⬝ᵥ (At *ᵥ u))) :=
          le_trans (hAnLoewHi u) (mul_le_mul_of_nonneg_left (hA'Upper u) (by positivity))
      _ = ((1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) * ((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1))) * (u ⬝ᵥ (At *ᵥ u)) := by ring
      _ ≤ (1 + 2 / (D : ℝ) ^ 2) * (u ⬝ᵥ (At *ᵥ u)) := mul_le_mul_of_nonneg_right hcoef hAtu0
      _ ≤ (1 + 2 / (D : ℝ) ^ 2) * (((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) * (u ⬝ᵥ u)) :=
          mul_le_mul_of_nonneg_left (hAtUpper u) (by positivity)
      _ = ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1)) * (u ⬝ᵥ u) := by rw [pow_succ]; ring
  have hLamT1 : (2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1) ≤ (2 : ℝ) ^ (210 * D * D) := by
    have h1 : 1 + 2 / (D : ℝ) ^ 2 ≤ 2 := by
      have : 2 / (D : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      linarith
    rw [pow_succ]
    calc (2 : ℝ) ^ (6 * D * D) * ((1 + 2 / (D : ℝ) ^ 2) ^ t * (1 + 2 / (D : ℝ) ^ 2))
        = ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) * (1 + 2 / (D : ℝ) ^ 2) := by ring
      _ ≤ (2 : ℝ) ^ (200 * D * D) * 2 := mul_le_mul hLamT h1 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (200 * D * D + 1) := (pow_succ _ _).symm
      _ ≤ (2 : ℝ) ^ (210 * D * D) := pow_le_pow_right₀ (by norm_num) (mul_sq_add_le hD (by decide))
  -- Guard 3 (`okX && okM`) passes!
  have hAnEntry : ∀ i j : Fin D, |ANext i j| ≤ (2 : ℝ) ^ (210 * D * D) := by
    intro i j
    have hdiag : ∀ k : Fin D, ANext k k ≤ (2 : ℝ) ^ (210 * D * D) := fun k => by
      have hu := hAnUpper (Pi.single k 1)
      have h1 : (Pi.single k (1 : ℝ)) ⬝ᵥ (ANext *ᵥ Pi.single k 1) = ANext k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2 : (Pi.single k (1 : ℝ)) ⬝ᵥ (Pi.single k 1) = 1 := by simp [dotProduct, Pi.single_apply]
      rw [h1, h2, mul_one] at hu; exact le_trans hu hLamT1
    have hcs := posDef_cauchy_schwarz hAnPos (Pi.single i 1) (Pi.single j 1)
    have hij : (Pi.single i (1 : ℝ)) ⬝ᵥ (ANext *ᵥ Pi.single j 1) = ANext i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ (ANext *ᵥ Pi.single i 1) = ANext i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hjj : (Pi.single j (1 : ℝ)) ⬝ᵥ (ANext *ᵥ Pi.single j 1) = ANext j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hij, hii, hjj] at hcs
    have hjj0 : 0 ≤ ANext j j := hjj ▸ posDef_dot_nonneg hAnPos (Pi.single j 1)
    have hsq : (ANext i j) ^ 2 ≤ ((2 : ℝ) ^ (210 * D * D)) ^ 2 := by
      calc (ANext i j) ^ 2 ≤ ANext i i * ANext j j := hcs
        _ ≤ (2 : ℝ) ^ (210 * D * D) * (2 : ℝ) ^ (210 * D * D) :=
            mul_le_mul (hdiag i) (hdiag j) hjj0 (by positivity)
        _ = ((2 : ℝ) ^ (210 * D * D)) ^ 2 := (sq _).symm
    rw [← sq_abs] at hsq; exact le_of_sq_le_sq hsq (by positivity)
  have hxNextBound : ∀ i : Fin D, |xNext i| ≤ (2 : ℝ) ^ (250 * D * D) := by
    intro i
    have hcInE : (cStar - xNext) ⬝ᵥ (ANext⁻¹ *ᵥ (cStar - xNext)) ≤ 1 := hAnCont cStar (hBall' cStar (by simp; positivity))
    let lam1 : ℝ := (2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1)
    have hLamPos : 0 < lam1 := by dsimp only [lam1]; positivity
    let Mup : Matrix (Fin D) (Fin D) ℝ := lam1 • (1 : Matrix (Fin D) (Fin D) ℝ)
    have hMupPos : Mup.PosDef := posDef_scale_one hLamPos
    have hMupInv : Mup⁻¹ = lam1⁻¹ • (1 : Matrix (Fin D) (Fin D) ℝ) := by
      apply Matrix.inv_eq_right_inv
      dsimp only [Mup]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (ne_of_gt hLamPos), one_smul]
    have hInvUp := posDef_loewner_inv hAnPos hMupPos (fun u => by
      simpa [Mup, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hAnUpper u)
    have hdiffSq : (cStar i - xNext i) ^ 2 ≤ lam1 := by
      have h1 := hInvUp (cStar - xNext)
      rw [hMupInv] at h1
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
      have h2 : (cStar - xNext) ⬝ᵥ (cStar - xNext) ≤ lam1 := by
        have := le_trans h1 hcInE; rwa [inv_mul_le_iff₀ hLamPos, mul_one] at this
      calc (cStar i - xNext i) ^ 2 = (cStar - xNext) i * (cStar - xNext) i := by simp [sq]
        _ ≤ (cStar - xNext) ⬝ᵥ (cStar - xNext) :=
            Finset.single_le_sum (fun k _ => mul_self_nonneg ((cStar - xNext) k)) (Finset.mem_univ i)
        _ ≤ lam1 := h2
    have hdiffAbs : |cStar i - xNext i| ≤ (2 : ℝ) ^ (210 * D * D) := by
      have h1 : (cStar i - xNext i) ^ 2 ≤ ((2 : ℝ) ^ (210 * D * D)) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (210 * D * D) := one_le_pow₀ (by norm_num)
        have : lam1 ≤ ((2 : ℝ) ^ (210 * D * D)) ^ 2 := by nlinarith
        linarith
      rw [← sq_abs] at h1; exact le_of_sq_le_sq h1 (by positivity)
    have hcAbs : |cStar i| ≤ (2 : ℝ) ^ (3 * D * D) := by
      have h1 := (hBall0 cStar (by simp)).2
      have hsq : (cStar i) ^ 2 ≤ ((2 : ℝ) ^ (3 * D * D)) ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun k => (cStar k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)) h1
      rw [← sq_abs] at hsq; exact le_of_sq_le_sq hsq (by positivity)
    have htri : |xNext i| ≤ |cStar i| + |cStar i - xNext i| := by
      have := abs_add_le (cStar i) (xNext i - cStar i); simpa [abs_sub_comm] using this
    have hsum : (2 : ℝ) ^ (3 * D * D) + (2 : ℝ) ^ (210 * D * D) ≤ (2 : ℝ) ^ (250 * D * D) := by
      have h1 : (2 : ℝ) ^ (3 * D * D) ≤ (2 : ℝ) ^ (210 * D * D) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
      have h2 : 2 * (2 : ℝ) ^ (210 * D * D) ≤ (2 : ℝ) ^ (250 * D * D) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (mul_sq_add_le hD (by decide))
      linarith
    linarith
  have hOkX : X'.all (fun z => decide (z.natAbs ≤ Mcap)) = true := by
    rw [List.all_eq_true]; intro z hz; simp only [decide_eq_true_eq]
    rcases List.mem_iff_getElem.mp hz with ⟨idx, hidx, rfl⟩
    have hXlen' : X'.length = D := by simp [X', hXlen, gInt, hMvLen]
    have hlt : idx < D := by omega
    have hb := hxNextBound ⟨idx, hlt⟩
    have hget : xNext ⟨idx, hlt⟩ = (X'[idx] : ℝ) / (S : ℝ) := by
      simp [xNext, listToVecR, List.getElem?_eq_getElem hidx]
    rw [hget, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos] at hb
    have hpow : (2 : ℝ) ^ (250 * D * D) * (S : ℝ) ≤ (Mcap : ℝ) := by
      dsimp only [S, Mcap, ellScaleExp, ellCapExp]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by
        have h1 : 250 * D * D + 1000 * D * D = 1250 * D * D := by ring
        rw [h1]; exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
    have hnatR : (X'[idx].natAbs : ℝ) ≤ (Mcap : ℝ) := by
      have : (X'[idx].natAbs : ℝ) = |(X'[idx] : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this]; exact le_trans hb hpow
    exact_mod_cast hnatR
  have hOkM : M'.all (fun row => row.all (fun z => decide (z.natAbs ≤ Mcap))) = true := by
    rw [List.all_eq_true]; intro row hrow; rw [List.all_eq_true]; intro z hz; simp only [decide_eq_true_eq]
    rcases List.mem_map.mp hrow with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    rcases List.mem_map.mp hz with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
    have hb := hAnEntry ⟨i, hi⟩ ⟨j, hj⟩
    have hget : ANext ⟨i, hi⟩ ⟨j, hj⟩ =
        ((divIntPos (c1 * ((((D + 1) * S : ℕ) : ℤ) * ((st.2[i]?.getD [])[j]?.getD 0) -
          2 * (gInt[i]?.getD 0) * (gInt[j]?.getD 0))) den : ℤ) : ℝ) / (S : ℝ) := by
      simp [ANext, listToMatR, M', hi, hj]
    rw [hget, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos] at hb
    have hpow : (2 : ℝ) ^ (210 * D * D) * (S : ℝ) ≤ (Mcap : ℝ) := by
      dsimp only [S, Mcap, ellScaleExp, ellCapExp]
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by
        have h1 : 210 * D * D + 1000 * D * D = 1210 * D * D := by ring
        rw [h1]; exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
    have hnatR : ((divIntPos (c1 * ((((D + 1) * S : ℕ) : ℤ) * ((st.2[i]?.getD [])[j]?.getD 0) -
        2 * (gInt[i]?.getD 0) * (gInt[j]?.getD 0))) den).natAbs : ℝ) ≤ (Mcap : ℝ) := by
      have : ((divIntPos (c1 * ((((D + 1) * S : ℕ) : ℤ) * ((st.2[i]?.getD [])[j]?.getD 0) -
          2 * (gInt[i]?.getD 0) * (gInt[j]?.getD 0))) den).natAbs : ℝ) =
          |((divIntPos (c1 * ((((D + 1) * S : ℕ) : ℤ) * ((st.2[i]?.getD [])[j]?.getD 0) -
          2 * (gInt[i]?.getD 0) * (gInt[j]?.getD 0))) den : ℤ) : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this]; exact le_trans hb hpow
    exact_mod_cast hnatR
  have hStepEq : st' = (X', M') := by
    dsimp only [st']
    unfold ellipsoidStepInt
    dsimp only
    rw [hViolsEq]
    have hqFalse : (decide (Q < ((S / (4 * D * D) : ℕ) : ℤ)) || decide (Q ≤ 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, not_le]
      exact ⟨hQgeMin, hQposInt⟩
    have haFalse : decide (αInt = 0) = false := decide_eq_false (ne_of_gt hαIntPos)
    dsimp only [Mv, Q, αInt, gInt, X', c1, den, M'] at hqFalse haFalse hOkX hOkM ⊢
    rw [hqFalse, haFalse, hOkX, hOkM]
    simp
  change (listToMatR D S st'.2).PosDef ∧
    (∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (y - listToVecR D S st'.1) ⬝ᵥ ((listToMatR D S st'.2)⁻¹ *ᵥ (y - listToVecR D S st'.1)) ≤ 1) ∧
    (∀ u : Fin D → ℝ, u ⬝ᵥ ((listToMatR D S st'.2) *ᵥ u) ≤
      ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ (t + 1)) * (u ⬝ᵥ u)) ∧
    (listToMatR D S st'.2).det ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D
  rw [hStepEq]
  refine ⟨hAnPos, fun y hy => hAnCont y (hBall' y hy), hAnUpper, ?_⟩
  have hShrink := ellipsoid_det_shrink_factor hD
  calc ANext.det
      ≤ (1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D * AExact.det := hAnDet
    _ = ((1 + 2 * (1 / (12 * (D : ℝ) ^ 2))) ^ D *
        (((D : ℝ) ^ 2 / ((D : ℝ) ^ 2 - 1)) ^ D * (((D : ℝ) - 1) / ((D : ℝ) + 1)))) * At.det := by
        rw [hA'Det]; ring
    _ ≤ Real.exp (-1 / (6 * (D : ℝ))) * At.det :=
        mul_le_mul_of_nonneg_right hShrink (le_of_lt hAtPos.det_pos)
    _ ≤ Real.exp (-1 / (6 * (D : ℝ))) * (Real.exp (-(t : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D) :=
        mul_le_mul_of_nonneg_left hAtDet (by positivity)
    _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring

/-- Main correctness theorem for the fixed-point integer Khachiyan ellipsoid method:
whenever `V ⊆ {-1, 0, 1}^D` (`D ≥ 3`) is strictly linearly separable over `ℝ`,
`ellipsoidRunInt D (2^(1000*D^2)) (2^(1300*D^2)) V (60*D^4)` terminates at a state `(X, M)`
whose center `X` has length `D`, entries bounded by `2^(1300*D^2)`, and satisfies `∀ v ∈ V, 0 < dotInt X v`. -/
theorem ellipsoid_finds_separator {D : ℕ} (hD : 3 ≤ D)
    (V : List (List ℤ))
    (hVlen : ∀ v ∈ V, v.length = D)
    (hVbound : ∀ v ∈ V, ∀ k : Fin D, |v[k.val]?.getD 0| ≤ 1)
    (hFeas : ∃ c₀ : Fin D → ℝ, ∀ v ∈ V, 0 < ∑ k : Fin D, c₀ k * (v[k.val]?.getD 0 : ℝ)) :
    let S := 2 ^ ellScaleExp D
    let Mcap := 2 ^ ellCapExp D
    let res := ellipsoidRunInt D S Mcap V (ellIters D)
    res.1.length = D ∧
    (∀ z ∈ res.1, z.natAbs ≤ Mcap) ∧
    (∀ v ∈ V, 0 < dotInt res.1 v) := by
  intro S Mcap res
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (S : ℝ) := by dsimp only [S]; positivity
  let vToFn : List ℤ → (Fin D → ℤ) := fun v k => v[k.val]?.getD 0
  let Vset : Finset (Fin D → ℤ) := (V.map vToFn).toFinset
  have hVsetB : ∀ w ∈ Vset, ∀ k, |w k| ≤ 1 := by
    intro w hw k; rw [List.mem_toFinset] at hw
    rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hVbound v hv k
  have hVsetFeas : ∃ c₀ : Fin D → ℝ, ∀ w ∈ Vset, 0 < ∑ k : Fin D, c₀ k * (w k : ℝ) := by
    obtain ⟨c₀, hc₀⟩ := hFeas; refine ⟨c₀, fun w hw => ?_⟩
    rw [List.mem_toFinset] at hw; rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hc₀ v hv
  obtain ⟨cStar, hBall0Set⟩ := exists_ball_in_cone hD Vset hVsetB hVsetFeas
  have hBall0 : ∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ (1 / (2 * (D : ℝ))) ^ 2) →
      (∀ v ∈ V, 0 < ∑ k : Fin D, y k * (v[k.val]?.getD 0 : ℝ)) ∧
      (∑ k : Fin D, (y k) ^ 2 ≤ ((2 : ℝ) ^ (3 * D * D)) ^ 2) := fun y hy =>
    ⟨fun v hv => (hBall0Set y hy).1 (vToFn v) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)),
     (hBall0Set y hy).2⟩
  let ρ : ℝ := 1 / (2 * (D : ℝ))
  have hρPos : 0 < ρ := by dsimp only [ρ]; positivity
  have hLenCap : ∀ (t : ℕ),
      let st := ellipsoidRunInt D S Mcap V t
      st.1.length = D ∧ st.2.length = D ∧ (∀ row ∈ st.2, row.length = D) ∧
      (∀ i j : Fin D, (st.2[i.val]?.getD [])[j.val]?.getD 0 = (st.2[j.val]?.getD [])[i.val]?.getD 0) ∧
      (∀ z ∈ st.1, z.natAbs ≤ Mcap) := by
    intro t
    induction t with
    | zero =>
      simp only [ellipsoidRunInt, List.replicate_zero, List.foldl_nil, initEllipsoidInt]
      refine ⟨by simp, by simp, ?_, ?_, ?_⟩
      · intro row hrow; rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩; simp
      · intro i j
        simp only [List.getElem?_map, List.getElem?_range i.isLt, List.getElem?_range j.isLt,
          Option.map_some, Option.getD_some, eq_comm]
      · intro z hz; rw [List.mem_replicate] at hz; rw [hz.2]; simp
    | succ t ih =>
      have hstep : ellipsoidRunInt D S Mcap V (t + 1) =
          ellipsoidStepInt D S Mcap V (ellipsoidRunInt D S Mcap V t) := by
        unfold ellipsoidRunInt; rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      unfold ellipsoidStepInt; dsimp only
      split
      · exact ih
      · rename_i v vs _
        split_ifs with hq ha hok
        · exact ih
        · exact ih
        · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
          refine ⟨?_, by simp, ?_, ?_, hok.1⟩
          · simp only [List.length_zipWith, ih.1, List.length_map, matVecInt, ih.2.1, min_self]
          · intro row hrow; rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩; simp
          · intro i j
            simp only [List.getElem?_map, List.getElem?_range i.isLt, List.getElem?_range j.isLt,
              Option.map_some, Option.getD_some]
            congr 1; rw [ih.2.2.2.1 i j]; ring
        · exact ih
  have hResBasic := hLenCap (ellIters D)
  refine ⟨hResBasic.1, hResBasic.2.2.2.2, ?_⟩
  by_contra hNotSep
  push Not at hNotSep
  have hFixed : ∀ (t : ℕ), (∀ v ∈ V, 0 < dotInt (ellipsoidRunInt D S Mcap V t).1 v) →
      ∀ k : ℕ, ellipsoidRunInt D S Mcap V (t + k) = ellipsoidRunInt D S Mcap V t := by
    intro t hsep k
    induction k with
    | zero => rfl
    | succ k ihk =>
      have h1 : ellipsoidRunInt D S Mcap V (t + (k + 1)) =
          ellipsoidStepInt D S Mcap V (ellipsoidRunInt D S Mcap V (t + k)) := by
        unfold ellipsoidRunInt
        rw [show t + (k + 1) = (t + k) + 1 by omega, List.replicate_succ', List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      rw [h1, ihk]; unfold ellipsoidStepInt
      have hfilt : V.filter (fun v => decide (dotInt (ellipsoidRunInt D S Mcap V t).1 v ≤ 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro v hv; simp only [decide_eq_true_eq, not_le]; exact hsep v hv
      simp [hfilt]
  have hNeverSep : ∀ t ≤ ellIters D, ¬ (∀ v ∈ V, 0 < dotInt (ellipsoidRunInt D S Mcap V t).1 v) := by
    intro t ht hsep
    have heq := hFixed t hsep (ellIters D - t); rw [Nat.add_sub_of_le ht] at heq
    obtain ⟨v, hv, hvle⟩ := hNotSep
    have hpos := hsep v hv; dsimp only [res] at hvle; rw [heq] at hvle; omega
  have hEllInv : ∀ t ≤ ellIters D,
      let st := ellipsoidRunInt D S Mcap V t
      let xt := listToVecR D S st.1
      let At := listToMatR D S st.2
      At.PosDef ∧
      (∀ y : Fin D → ℝ, (∑ k : Fin D, (y k - cStar k) ^ 2 ≤ ρ ^ 2) → (y - xt) ⬝ᵥ (At⁻¹ *ᵥ (y - xt)) ≤ 1) ∧
      (∀ u : Fin D → ℝ, u ⬝ᵥ (At *ᵥ u) ≤ ((2 : ℝ) ^ (6 * D * D) * (1 + 2 / (D : ℝ) ^ 2) ^ t) * (u ⬝ᵥ u)) ∧
      At.det ≤ Real.exp (-(t : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [ellipsoidRunInt, List.replicate_zero, List.foldl_nil]
      have hX0 : listToVecR D S (initEllipsoidInt D S).1 = 0 := by
        funext i; simp [listToVecR, initEllipsoidInt, i.isLt]
      have hA0 : listToMatR D S (initEllipsoidInt D S).2 = ((2 : ℝ) ^ (6 * D * D)) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
        ext i j
        simp only [listToMatR, initEllipsoidInt, List.getElem?_map, List.getElem?_range i.isLt,
          List.getElem?_range j.isLt, Option.map_some, Option.getD_some, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, decide_true, mul_one]
          rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            mul_div_cancel_right₀ _ (ne_of_gt hSpos)]
        · have hne : ¬ (i.val = j.val) := fun h => hij (Fin.ext h)
          simp [hij, hne]
      rw [hX0, hA0]
      have hR0Pos : (0 : ℝ) < (2 : ℝ) ^ (6 * D * D) := by positivity
      have hInv0 : (((2 : ℝ) ^ (6 * D * D)) • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ =
          (((2 : ℝ) ^ (6 * D * D))⁻¹) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (ne_of_gt hR0Pos), one_smul]
      refine ⟨posDef_scale_one hR0Pos, ?_, ?_, ?_⟩
      · intro y hy
        rw [sub_zero, hInv0]
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hyNorm := (hBall0 y hy).2
        have hpow : ((2 : ℝ) ^ (3 * D * D)) ^ 2 = (2 : ℝ) ^ (6 * D * D) := by rw [← pow_mul]; congr 1; ring
        rw [hpow] at hyNorm
        have hyDot : y ⬝ᵥ y = ∑ k : Fin D, (y k) ^ 2 := by apply Finset.sum_congr rfl; intro k _; ring
        rw [hyDot, inv_mul_le_iff₀ hR0Pos, mul_one]; exact hyNorm
      · intro u; simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      · simp [Fintype.card_fin]
    | succ t ih =>
      intro htSucc
      have htLe : t ≤ ellIters D := by omega
      obtain ⟨hAtPos, hAtBall, hAtUpper, hAtDet⟩ := ih htLe
      have hBasicT := hLenCap t
      have hstep : ellipsoidRunInt D S Mcap V (t + 1) =
          ellipsoidStepInt D S Mcap V (ellipsoidRunInt D S Mcap V t) := by
        unfold ellipsoidRunInt; rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep]
      exact ellipsoid_step_round_ok hD htLe V hVlen hVbound hBall0 (ellipsoidRunInt D S Mcap V t)
        hBasicT.1 hBasicT.2.1 hBasicT.2.2.1 hBasicT.2.2.2.1 (hNeverSep t htLe)
        hAtPos hAtBall hAtUpper hAtDet
  -- Final volume contradiction at `t = ellIters D`
  obtain ⟨hATPos, hATBall, _, hATDet⟩ := hEllInv (ellIters D) le_rfl
  set AT := listToMatR D S (ellipsoidRunInt D S Mcap V (ellIters D)).2
  have hATLower := posDef_ball_lower_bound hATPos (listToVecR D S (ellipsoidRunInt D S Mcap V (ellIters D)).1)
    cStar hρPos hATBall
  let Bρ : Matrix (Fin D) (Fin D) ℝ := (ρ ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)
  have hDetLo : (ρ ^ 2) ^ D ≤ AT.det := by
    have h := posDef_det_le_det (posDef_scale_one (sq_pos_of_pos hρPos)) hATPos.isHermitian (fun u => by
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using hATLower u)
    simpa [Fintype.card_fin] using h
  have hDetContra : Real.exp (-(ellIters D : ℝ) / (6 * (D : ℝ))) * ((2 : ℝ) ^ (6 * D * D)) ^ D < (ρ ^ 2) ^ D := by
    have hexpEq : -(ellIters D : ℝ) / (6 * (D : ℝ)) = -(10 * (D : ℝ) ^ 3) := by
      dsimp only [ellIters]; push_cast; field_simp [ne_of_gt hDpos]; ring
    rw [hexpEq, Real.exp_neg]
    have h2pow : ((2 : ℝ) ^ (6 * D * D)) ^ D = (2 : ℝ) ^ (6 * D ^ 3) := by rw [← pow_mul]; congr 1; ring
    rw [h2pow]
    have hρInv : (ρ ^ 2) ^ D = ((2 * (D : ℝ)) ^ (2 * D))⁻¹ := by
      dsimp only [ρ]; rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm]
    rw [hρInv, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), lt_inv_mul_iff₀ (by positivity)]
    have h2Dle : (2 * (D : ℝ)) ^ (2 * D) ≤ (2 : ℝ) ^ (3 * D ^ 3) := by
      have h1 : 2 * D ≤ 2 ^ (D + 1) := by have := Nat.lt_two_pow_self (n := D); rw [pow_succ']; omega
      have h2 : (2 * D) ^ (2 * D) ≤ (2 ^ (D + 1)) ^ (2 * D) := Nat.pow_le_pow_left h1 _
      have h3 : (2 ^ (D + 1)) ^ (2 * D) ≤ 2 ^ (3 * D ^ 3) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (nat_ell_bounds hD).2.2.2.2
      exact_mod_cast le_trans h2 h3
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hePow : (2 : ℝ) ^ (10 * D ^ 3) < Real.exp (10 * (D : ℝ) ^ 3) := by
      have h1 : Real.exp (10 * (D : ℝ) ^ 3) = (Real.exp 1) ^ (10 * D ^ 3) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1]; exact pow_lt_pow_left₀ he1 (by norm_num) (by positivity)
    calc (2 * (D : ℝ)) ^ (2 * D) * (2 : ℝ) ^ (6 * D ^ 3)
        ≤ (2 : ℝ) ^ (3 * D ^ 3) * (2 : ℝ) ^ (6 * D ^ 3) := mul_le_mul_of_nonneg_right h2Dle (by positivity)
      _ = (2 : ℝ) ^ (9 * D ^ 3) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (10 * D ^ 3) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (D ^ 3) (by decide))
      _ < Real.exp (10 * (D : ℝ) ^ 3) := hePow
  linarith

end OMA.TwoHalfH2.Math


/-! ## Part 3: Polynomial-Time Primitives for `ℤ`, `Nat.sqrt`, Ellipsoid, and `F_H2` / `G_H2` -/

namespace OMA.TwoHalfH2.Poly

open Computability
open OMA.TwoHalfH2.PT OMA.TwoHalfH2.PT.BitstringEncoding
open OMA.TwoHalfH2.PT.ComplexityTheory OMA.TwoHalfH2.PT.PolyTimeLib OMA.TwoHalfH2.PT.PolyTimeRatLib
open OMA.TwoHalfH2.PolyBridge OMA.TwoHalfH2.FPBridge
open OMA.TwoHalfH2.Math
open OMA.S_g_learn_two_halfspaces_distribution_free

/-! ### 3A. Self-Delimiting `unframe`, `filterRange`, `sliceList`, `findRoot9`, `countBool` -/

lemma flatMap_constLen_length {α β : Type*} (xs : List α) (g : α → List β) (L : ℕ)
    (hL : ∀ x ∈ xs, (g x).length = L) : (xs.flatMap g).length = xs.length * L := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, hL a (List.mem_cons_self ..),
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, Nat.add_comm]

lemma flatMap_range_getElem? {β : Type*} (N L : ℕ) (g : ℕ → List β)
    (hL : ∀ i < N, (g i).length = L) {i j : ℕ} (hi : i < N) (hj : j < L) :
    ((List.range N).flatMap g)[i * L + j]? = (g i)[j]? := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ N) (i : ℕ) (hi : i < k),
      ((List.range k).flatMap g)[i * L + j]? = (g i)[j]? := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hpreLen : ((List.range k).flatMap g).length = k * L := by
        rw [flatMap_constLen_length _ _ L (fun x hx => hL x (by rw [List.mem_range] at hx; omega)),
          List.length_range]
      by_cases hik : i < k
      · have hlt : i * L + j < ((List.range k).flatMap g).length := by
          rw [hpreLen]
          calc i * L + j < i * L + L := by omega
            _ = (i + 1) * L := by rw [Nat.succ_mul]
            _ ≤ k * L := Nat.mul_le_mul_right L (by omega)
        rw [List.getElem?_append_left hlt]
        exact ih (by omega) i hik
      · have hieq : i = k := by omega
        subst hieq
        have hge : ((List.range i).flatMap g).length ≤ i * L + j := by rw [hpreLen]; omega
        rw [List.getElem?_append_right hge, hpreLen, Nat.add_sub_cancel_left]
  exact hgen N le_rfl i hi

def unframeStep (st : (ℕ × ℕ) × (List Bool × List Bool)) (b : Bool) :
    (ℕ × ℕ) × (List Bool × List Bool) :=
  if decide (st.1.1 = 0) then
    if b then ((0, st.1.2 + 1), st.2)
    else if decide (st.1.2 = 0) then ((2, 0), st.2)
    else ((1, st.1.2), st.2)
  else if decide (st.1.1 = 1) then
    if decide (st.1.2 = 1) then ((2, 0), (st.2.1 ++ [b], st.2.2))
    else ((1, st.1.2 - 1), (st.2.1 ++ [b], st.2.2))
  else
    ((2, 0), (st.2.1, st.2.2 ++ [b]))

def unframe (w : List Bool) : List Bool × List Bool :=
  (w.foldl unframeStep ((0, 0), ([], []))).2

lemma unframe_foldl_inv (d : List Bool) :
    let st := d.foldl unframeStep ((0, 0), ([], []))
    st.1.1 ≤ 2 ∧ st.1.2 ≤ d.length ∧ st.2.1.length + st.2.2.length ≤ d.length := by
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton prefD b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    generalize hst : prefD.foldl unframeStep ((0, 0), ([], [])) = st at ih ⊢
    unfold unframeStep
    split_ifs <;> simp <;> omega

lemma unframe_len_le (w : List Bool) :
    (unframe w).1.length ≤ w.length ∧ (unframe w).2.length ≤ w.length := by
  have h := (unframe_foldl_inv w).2.2
  unfold unframe; omega

lemma unframe_foldl_rep_true (k : ℕ) (r : ℕ) (h t : List Bool) :
    (List.replicate k true).foldl unframeStep ((0, r), (h, t)) = ((0, r + k), (h, t)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [unframeStep, decide_true, ↓reduceIte]
    rw [ih (r + 1)]
    congr 2; omega

lemma unframe_foldl_mode1 (xs : List Bool) (h t : List Bool) (hne : xs ≠ []) :
    xs.foldl unframeStep ((1, xs.length), (h, t)) = ((2, 0), (h ++ xs, t)) := by
  induction xs generalizing h with
  | nil => exact absurd rfl hne
  | cons b rest ih =>
    rw [List.foldl_cons]
    cases rest with
    | nil => simp [unframeStep]
    | cons b2 rest2 =>
      have hlen : (b :: b2 :: rest2).length = (b2 :: rest2).length + 1 := rfl
      have hne1 : ¬ ((b2 :: rest2).length + 1 = 1) := by simp
      simp only [unframeStep, hlen, show decide (1 = 0) = false from rfl,
        decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        hne1, Nat.add_sub_cancel]
      rw [ih (h ++ [b]) (List.cons_ne_nil b2 rest2)]
      simp [List.append_assoc]

lemma unframe_foldl_mode2 (xs : List Bool) (h t : List Bool) :
    xs.foldl unframeStep ((2, 0), (h, t)) = ((2, 0), (h, t ++ xs)) := by
  induction xs generalizing t with
  | nil => simp
  | cons b rest ih =>
    rw [List.foldl_cons]
    simp only [unframeStep, show decide (2 = 0) = false from rfl,
      show decide (2 = 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [ih (t ++ [b])]
    simp [List.append_assoc]

lemma unframe_frame_append (x rest : List Bool) :
    unframe (frame x ++ rest) = (x, rest) := by
  unfold unframe frame
  rw [List.append_assoc, List.append_assoc, List.foldl_append, unframe_foldl_rep_true,
    Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [unframeStep, decide_true, ↓reduceIte, Bool.false_eq_true]
  cases hx : x with
  | nil =>
    simp only [List.length_nil, decide_true, ↓reduceIte, List.nil_append]
    rw [unframe_foldl_mode2]; simp
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hlen0 : ¬ ((b :: bs).length = 0) := by simp
    simp only [hlen0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.foldl_append, unframe_foldl_mode1 (b :: bs) [] [] hne, List.nil_append,
      unframe_foldl_mode2, List.nil_append]

lemma unframe_tuple2 (a b : List Bool) :
    let p := unframe (tuple [a, b])
    p.1 = a ∧ (unframe p.2).1 = b := by
  have h1 : tuple [a, b] = frame a ++ (frame b ++ []) := by simp [tuple]
  dsimp only
  rw [h1, unframe_frame_append, unframe_frame_append]
  exact ⟨rfl, rfl⟩

lemma unframe_tuple3 (a b c : List Bool) :
    let p := unframe (tuple [a, b, c])
    p.1 = a ∧ (unframe p.2).1 = b := by
  have h1 : tuple [a, b, c] = frame a ++ (frame b ++ frame c) := by simp [tuple]
  dsimp only
  rw [h1, unframe_frame_append, unframe_frame_append]
  exact ⟨rfl, rfl⟩

lemma bitEncode_nat_len_le (n : ℕ) : (bitEncode n).length ≤ n := by
  change (encodeNat n).length ≤ n
  rcases encodeNat_canonical n with hnil | hlast
  · rw [hnil]; simp
  · have hge := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at hge
    have hpos : 1 ≤ (encodeNat n).length :=
      Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr (by intro h; rw [h] at hlast; simp at hlast)).ne'
    have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (k - 1) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
          have h1 := ih (by omega)
          have h2 : k' + 1 - 1 + 1 = k' + 1 := by omega
          calc k' + 1 + 1 ≤ (k' + 1) + (k' + 1) := by omega
            _ = 2 * (k' + 1) := by ring
            _ ≤ 2 * 2 ^ (k' + 1 - 1) := Nat.mul_le_mul_left 2 h1
            _ = 2 ^ (k' + 1 - 1 + 1) := by rw [pow_succ']
            _ = 2 ^ (k' + 1) := by rw [h2]
    exact le_trans (hpow _ hpos) hge

lemma isPolyTime_unframe : IsPolyTime unframe := by
  have hStep : IsPolyTime (fun p : (Bool × ((ℕ × ℕ) × (List Bool × List Bool))) × Bool =>
      unframeStep p.1.2 p.2) := by
    let α := (Bool × ((ℕ × ℕ) × (List Bool × List Bool))) × Bool
    have hSt : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hM : IsPolyTime (fun p : α => p.1.2.1.1) :=
      isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_fst
    have hR : IsPolyTime (fun p : α => p.1.2.1.2) :=
      isPolyTime_comp (isPolyTime_comp hSt isPolyTime_fst) isPolyTime_snd
    have hPair : IsPolyTime (fun p : α => p.1.2.2) := isPolyTime_comp hSt isPolyTime_snd
    have hHd : IsPolyTime (fun p : α => p.1.2.2.1) := isPolyTime_comp hPair isPolyTime_fst
    have hTl : IsPolyTime (fun p : α => p.1.2.2.2) := isPolyTime_comp hPair isPolyTime_snd
    have hB : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
    have hBS : IsPolyTime (fun p : α => [p.2]) := isPolyTime_comp hB isPolyTime_singleton
    exact isPolyTime_ite (combineP hM (isPolyTime_const 0) isPolyTime_eqNat)
      (isPolyTime_ite hB
        (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (combineP hR (isPolyTime_const 1) isPolyTime_addNat)) hPair)
        (isPolyTime_ite (combineP hR (isPolyTime_const 0) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) hPair)
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) hR) hPair)))
      (isPolyTime_ite (combineP hM (isPolyTime_const 1) isPolyTime_eqNat)
        (isPolyTime_ite (combineP hR (isPolyTime_const 1) isPolyTime_eqNat)
          (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair (combineP hHd hBS isPolyTime_append) hTl))
          (isPolyTime_pair (isPolyTime_pair (isPolyTime_const 1) (combineP hR (isPolyTime_const 1) isPolyTime_subNat))
            (isPolyTime_pair (combineP hHd hBS isPolyTime_append) hTl)))
        (isPolyTime_pair (isPolyTime_const (2, 0)) (isPolyTime_pair hHd (combineP hTl hBS isPolyTime_append))))
  let Pbound : Polynomial ℕ := Polynomial.C 40 * (Polynomial.X + Polynomial.C 2)
  have hBound : ∀ (u : Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun b g => unframeStep b g) ((0, 0), ([], [])))).length ≤
        Pbound.eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    obtain ⟨hm, hr, hht⟩ := unframe_foldl_inv done
    set st := done.foldl unframeStep ((0, 0), ([], []))
    have hN : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      have h1 : (done ++ rem).length ≤ (bitEncode (done ++ rem)).length := list_length_le_bitEncode_length _
      rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
    have hmB : (bitEncode st.1.1).length ≤ 2 := le_trans (bitEncode_nat_len_le _) hm
    have hrB : (bitEncode st.1.2).length ≤ done.length := le_trans (bitEncode_nat_len_le _) hr
    have hbit : (bitEncode st).length =
        2 * (2 * (bitEncode st.1.1).length + 1 + (bitEncode st.1.2).length) + 1 +
          (2 * (3 * st.2.1.length) + 1 + 3 * st.2.2.length) := by
      rcases st with ⟨⟨m0, r0⟩, h0, t0⟩
      simp only [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    have hev : Pbound.eval (bitEncode (u, done ++ rem)).length =
        40 * ((bitEncode (u, done ++ rem)).length + 2) := by
      dsimp only [Pbound]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    change (bitEncode st).length ≤ Pbound.eval (bitEncode (u, done ++ rem)).length
    rw [hbit, hev]
    omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ((0, 0), ([], []))) hStep Pbound hBound
  exact isPolyTime_comp
    (f := fun w : List Bool => w.foldl unframeStep ((0, 0), ([], [])))
    (g := Prod.snd)
    (combineP (isPolyTime_const false) isPolyTime_id hFold)
    isPolyTime_snd

def filterRange (u : List Bool) (k : ℕ) : List ℕ :=
  (List.range u.length).flatMap (fun i => if decide (i + 1 ≤ k) then [i] else [])

lemma filterRange_eq_range (u : List Bool) (k : ℕ) (hk : k ≤ u.length) :
    filterRange u k = List.range k := by
  unfold filterRange
  have hgen : ∀ (N : ℕ), k ≤ N →
      (List.range N).flatMap (fun i => if decide (i + 1 ≤ k) then [i] else []) = List.range k := by
    intro N
    induction N with
    | zero =>
      intro h
      have hk0 : k = 0 := by omega
      subst hk0; rfl
    | succ N ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      by_cases hkN : k ≤ N
      · rw [ih hkN, if_neg (by simp; omega), List.append_nil]
      · have hkEq : k = N + 1 := by omega
        subst hkEq
        rw [List.range_succ, if_pos (by simp)]
        congr 1
        have hself : ∀ m, (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1) then [i] else []) =
            List.range m := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, if_pos (by simp)]
            congr 1
            have : (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1 + 1) then [i] else []) =
                (List.range m).flatMap (fun i => if decide (i + 1 ≤ m + 1) then [i] else []) := by
              apply List.flatMap_congr
              intro i hi; rw [List.mem_range] at hi
              simp [show i + 1 ≤ m + 1 + 1 by omega, show i + 1 ≤ m + 1 by omega]
            rw [this, ihm]
        exact hself N
  exact hgen u.length hk

lemma isPolyTime_filterRange : IsPolyTime (fun p : List Bool × ℕ => filterRange p.1 p.2) :=
  isPolyTime_flatMapCtx
    (isPolyTime_comp (f := fun p : List Bool × ℕ => p.1) (g := fun xs : List Bool => List.range xs.length)
      isPolyTime_fst isPolyTime_listIndices)
    (isPolyTime_ite
      (combineP (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_leNat)
      (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
      (isPolyTime_const []))

def sliceList (w : List Bool) (start : ℕ) (idx : List ℕ) : List Bool :=
  idx.map (fun t => w[start + t]?.getD false)

lemma isPolyTime_sliceList :
    IsPolyTime (fun p : (List Bool × ℕ) × List ℕ => sliceList p.1.1 p.1.2 p.2) :=
  isPolyTime_mapCtx isPolyTime_snd
    (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
      (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        isPolyTime_snd isPolyTime_addNat)
      (isPolyTime_listGetD false))

def findRoot9 (input : List Bool) (m : ℕ) : ℕ :=
  ((List.range (false :: input).length).flatMap (fun c =>
    let c3 := c * c * c
    if decide (c3 * c3 * c3 = m) then [c] else [])).headD 0

lemma findRoot9_pow9 (input : List Bool) (r : ℕ) (hr : r ≤ input.length) :
    findRoot9 input (r ^ 9) = r := by
  unfold findRoot9
  have hpow : ∀ c : ℕ, c * c * c * (c * c * c) * (c * c * c) = c ^ 9 := fun c => by ring
  have huniq : ∀ c : ℕ, c ^ 9 = r ^ 9 ↔ c = r := fun c => by
    constructor
    · intro h; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Nat.pow_lt_pow_left hlt (by decide : 9 ≠ 0)) h
      · exact ne_of_gt (Nat.pow_lt_pow_left hgt (by decide : 9 ≠ 0)) h
    · intro h; subst h; rfl
  have hgen : ∀ (N : ℕ), r < N →
      (List.range N).flatMap (fun c =>
        let c3 := c * c * c
        if decide (c3 * c3 * c3 = r ^ 9) then [c] else []) = [r] := by
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ih =>
      intro h
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      dsimp only; simp only [hpow N, huniq N]
      by_cases hlt : r < N
      · rw [ih hlt, if_neg (by simp; omega), List.append_nil]
      · have hEq : r = N := by omega
        subst hEq; rw [if_pos (by simp)]
        have hEmpty : (List.range r).flatMap (fun c =>
            let c3 := c * c * c
            if decide (c3 * c3 * c3 = r ^ 9) then [c] else []) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro c hc; rw [List.mem_range] at hc
          dsimp only; simp only [hpow c, huniq c]; rw [if_neg (by simp; omega)]
        rw [hEmpty, List.nil_append]
  rw [hgen (false :: input).length (by simp; omega)]; rfl

lemma isPolyTime_findRoot9 : IsPolyTime (fun p : List Bool × ℕ => findRoot9 p.1 p.2) := by
  have hIdx : IsPolyTime (fun p : List Bool × ℕ => List.range (false :: p.1).length) :=
    isPolyTime_comp (f := fun p : List Bool × ℕ => false :: p.1)
      (g := fun xs : List Bool => List.range xs.length)
      (combineP (isPolyTime_const false) isPolyTime_fst isPolyTime_cons)
      isPolyTime_listIndices
  have hC3 : IsPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2 * q.2 * q.2) :=
    combineP (combineP isPolyTime_snd isPolyTime_snd isPolyTime_mulNat) isPolyTime_snd isPolyTime_mulNat
  have hC9 : IsPolyTime (fun q : (List Bool × ℕ) × ℕ =>
      let c3 := q.2 * q.2 * q.2; c3 * c3 * c3) :=
    combineP (combineP hC3 hC3 isPolyTime_mulNat) hC3 isPolyTime_mulNat
  exact isPolyTime_comp
    (isPolyTime_flatMapCtx hIdx
      (isPolyTime_ite
        (combineP hC9 (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_eqNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const [])))
    (isPolyTime_headD 0)

def countBool (bs : List Bool) : ℕ :=
  (bs.map (fun b => if b then 1 else 0)).sum

lemma countBool_eq_countP (bs : List Bool) : countBool bs = bs.countP id := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold countBool at ih ⊢
    cases b
    · simp [ih]
    · simp [ih]; omega

lemma isPolyTime_countBool : IsPolyTime countBool := by
  have hmap : IsPolyTime (fun bs : List Bool => bs.map (fun b => if b then (1 : ℕ) else 0)) :=
    isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const 1) (isPolyTime_const 0))
  exact isPolyTime_comp (f := fun bs : List Bool => bs.map (fun b => if b then (1 : ℕ) else 0))
    (g := List.sum) hmap isPolyTime_listSum

lemma countBool_fin_eq_card {m : ℕ} (P : Fin m → Bool) :
    countBool ((List.range m).map (fun i => if hi : i < m then P ⟨i, hi⟩ else false)) =
      (Finset.univ.filter (fun i : Fin m => P i = true)).card := by
  rw [countBool_eq_countP, List.countP_map]
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      (List.range k).countP (fun i => id (if hi : i < m then P ⟨i, hi⟩ else false)) =
        (Finset.univ.filter (fun i : Fin m => i.val < k ∧ P i = true)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih (by omega)]
      have hsplit : Finset.univ.filter (fun i : Fin m => i.val < k + 1 ∧ P i = true) =
          Finset.univ.filter (fun i : Fin m => i.val < k ∧ P i = true) ∪
          (if P ⟨k, hk⟩ = true then {⟨k, hk⟩} else ∅) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hjk : j.val < k
        · constructor
          · intro h; exact Or.inl ⟨hjk, h.2⟩
          · intro h; rcases h with h1 | h2
            · exact ⟨by omega, h1.2⟩
            · split_ifs at h2 with hp
              · rw [Finset.mem_singleton] at h2; have := congrArg Fin.val h2; dsimp only at this; omega
              · simp at h2
        · constructor
          · intro ⟨hlt, hp⟩; have hjEq : j = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
            subst hjEq; right; simp [hp]
          · intro h; rcases h with h1 | h2
            · omega
            · split_ifs at h2 with hp
              · rw [Finset.mem_singleton] at h2; rw [h2]; exact ⟨by dsimp only; omega, hp⟩
              · simp at h2
      rw [hsplit, Finset.card_union_of_disjoint]
      · dsimp only [id_eq]; have hkLt : k < m := by omega
        simp only [dif_pos hkLt]; cases hP : P ⟨k, hkLt⟩ <;> simp
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
        split_ifs at hj2 with hp
        · rw [Finset.mem_singleton] at hj2; have := congrArg Fin.val hj2; dsimp only at this; omega
        · simp at hj2
  have hfull := hgen m le_rfl
  have heq : Finset.univ.filter (fun i : Fin m => i.val < m ∧ P i = true) =
      Finset.univ.filter (fun i : Fin m => P i = true) := by ext i; simp
  rwa [heq] at hfull

/-! ### 3B. `IsPolyTime` for `ℤ` Arithmetic, `Nat.sqrt`, `ofBitsLE`, and `encIntVec` / `decIntVec` -/

lemma isPolyTime_intToPair : IsPolyTime (fun z : ℤ => (z.toNat, (-z).toNat)) :=
  isPolyTime_of_bitEncode_eq_cod isPolyTime_id (fun _ => rfl)

lemma isPolyTime_pairToInt : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have hNorm : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat (combineP isPolyTime_snd isPolyTime_fst isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod hNorm (fun p => ?_)
  change bitEncode (((p.1 : ℤ) - (p.2 : ℤ)).toNat, (-((p.1 : ℤ) - (p.2 : ℤ))).toNat) =
    bitEncode (p.1 - p.2, p.2 - p.1)
  congr 1; ext <;> dsimp only <;> omega

lemma isPolyTime_intOfNat : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have heq : (fun n : ℕ => (n : ℤ)) = (fun n : ℕ => ((n : ℤ) - (0 : ℤ))) := by funext n; omega
  rw [heq]
  exact combineP isPolyTime_id (isPolyTime_const 0) isPolyTime_pairToInt

lemma isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_comp (f := fun z : ℤ => (z.toNat, (-z).toNat)) (g := Prod.fst) isPolyTime_intToPair isPolyTime_fst

lemma isPolyTime_intNeg : IsPolyTime (fun z : ℤ => -z) := by
  have heq : (fun z : ℤ => -z) = (fun z : ℤ => (((-z).toNat : ℤ) - (z.toNat : ℤ))) := by
    funext z; omega
  rw [heq]
  exact isPolyTime_comp isPolyTime_intToPair
    (combineP isPolyTime_snd isPolyTime_fst isPolyTime_pairToInt)

lemma isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have heq : Int.natAbs = (fun z : ℤ => z.toNat + (-z).toNat) := by funext z; omega
  rw [heq]
  exact isPolyTime_comp isPolyTime_intToPair isPolyTime_addNat

lemma isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have heq : (fun p : ℤ × ℤ => p.1 + p.2) =
      (fun p : ℤ × ℤ => (((p.1.toNat + p.2.toNat : ℕ) : ℤ) - (((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) := by
    funext ⟨a, b⟩; omega
  rw [heq]
  have ha : IsPolyTime (fun p : ℤ × ℤ => (p.1.toNat, (-p.1).toNat)) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_intToPair
  have hb : IsPolyTime (fun p : ℤ × ℤ => (p.2.toNat, (-p.2).toNat)) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_intToPair
  exact combineP
    (combineP (isPolyTime_comp ha isPolyTime_fst) (isPolyTime_comp hb isPolyTime_fst) isPolyTime_addNat)
    (combineP (isPolyTime_comp ha isPolyTime_snd) (isPolyTime_comp hb isPolyTime_snd) isPolyTime_addNat)
    isPolyTime_pairToInt

lemma isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have heq : (fun p : ℤ × ℤ => p.1 - p.2) = (fun p : ℤ × ℤ => p.1 + (-p.2)) := by funext ⟨a, b⟩; omega
  rw [heq]
  exact combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_intNeg) isPolyTime_addInt

lemma isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  have heq : (fun p : ℤ × ℤ => p.1 * p.2) =
      (fun p : ℤ × ℤ =>
        (((p.1.toNat * p.2.toNat + (-p.1).toNat * (-p.2).toNat : ℕ) : ℤ) -
          ((p.1.toNat * (-p.2).toNat + (-p.1).toNat * p.2.toNat : ℕ) : ℤ))) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_lhs => rw [ha, hb]
    push_cast; ring
  rw [heq]
  have ha : IsPolyTime (fun p : ℤ × ℤ => (p.1.toNat, (-p.1).toNat)) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_intToPair
  have hb : IsPolyTime (fun p : ℤ × ℤ => (p.2.toNat, (-p.2).toNat)) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_intToPair
  have ha1 := isPolyTime_comp ha isPolyTime_fst
  have ha2 := isPolyTime_comp ha isPolyTime_snd
  have hb1 := isPolyTime_comp hb isPolyTime_fst
  have hb2 := isPolyTime_comp hb isPolyTime_snd
  exact combineP
    (combineP (combineP ha1 hb1 isPolyTime_mulNat) (combineP ha2 hb2 isPolyTime_mulNat) isPolyTime_addNat)
    (combineP (combineP ha1 hb2 isPolyTime_mulNat) (combineP ha2 hb1 isPolyTime_mulNat) isPolyTime_addNat)
    isPolyTime_pairToInt

lemma isPolyTime_leInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) := by
  have heq : (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) =
      (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat ≤ p.2.toNat + (-p.1).toNat)) := by
    funext ⟨a, b⟩; simp only [decide_eq_decide]; omega
  rw [heq]
  have ha : IsPolyTime (fun p : ℤ × ℤ => (p.1.toNat, (-p.1).toNat)) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_intToPair
  have hb : IsPolyTime (fun p : ℤ × ℤ => (p.2.toNat, (-p.2).toNat)) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_intToPair
  exact combineP
    (combineP (isPolyTime_comp ha isPolyTime_fst) (isPolyTime_comp hb isPolyTime_snd) isPolyTime_addNat)
    (combineP (isPolyTime_comp hb isPolyTime_fst) (isPolyTime_comp ha isPolyTime_snd) isPolyTime_addNat)
    isPolyTime_leNat

lemma isPolyTime_ltInt : IsPolyTime (fun p : ℤ × ℤ => decide (p.1 < p.2)) := by
  have heq : (fun p : ℤ × ℤ => decide (p.1 < p.2)) =
      (fun p : ℤ × ℤ => decide (p.1.toNat + (-p.2).toNat < p.2.toNat + (-p.1).toNat)) := by
    funext ⟨a, b⟩; simp only [decide_eq_decide]; omega
  rw [heq]
  have ha : IsPolyTime (fun p : ℤ × ℤ => (p.1.toNat, (-p.1).toNat)) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_intToPair
  have hb : IsPolyTime (fun p : ℤ × ℤ => (p.2.toNat, (-p.2).toNat)) :=
    isPolyTime_comp isPolyTime_snd isPolyTime_intToPair
  exact combineP
    (combineP (isPolyTime_comp ha isPolyTime_fst) (isPolyTime_comp hb isPolyTime_snd) isPolyTime_addNat)
    (combineP (isPolyTime_comp hb isPolyTime_fst) (isPolyTime_comp ha isPolyTime_snd) isPolyTime_addNat)
    isPolyTime_ltNat

lemma isPolyTime_divIntPos : IsPolyTime (fun p : ℤ × ℕ => divIntPos p.1 p.2) := by
  have heq : (fun p : ℤ × ℕ => divIntPos p.1 p.2) =
      (fun p : ℤ × ℕ =>
        if decide ((0 : ℤ) ≤ p.1) then ((p.1.toNat / p.2 : ℕ) : ℤ)
        else -((((-p.1).toNat / p.2 : ℕ) : ℤ))) := by
    funext ⟨a, b⟩; unfold divIntPos; by_cases h : 0 ≤ a <;> simp [h]
  rw [heq]
  exact isPolyTime_ite
    (combineP (isPolyTime_const (0 : ℤ)) isPolyTime_fst isPolyTime_leInt)
    (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) isPolyTime_snd isPolyTime_divNat)
      isPolyTime_intOfNat)
    (isPolyTime_comp
      (isPolyTime_comp
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_intNeg) isPolyTime_intToNat)
          isPolyTime_snd isPolyTime_divNat)
        isPolyTime_intOfNat)
      isPolyTime_intNeg)

lemma isPolyTime_listSumInt : IsPolyTime (fun xs : List ℤ => xs.sum) := by
  have heq : (fun xs : List ℤ => xs.sum) =
      (fun xs : List ℤ => (((xs.map Int.toNat).sum : ℕ) : ℤ) - (((xs.map (fun z => (-z).toNat)).sum : ℕ) : ℤ)) := by
    funext xs
    induction xs with
    | nil => simp
    | cons a rest ih => simp only [List.sum_cons, List.map_cons, ih]; omega
  rw [heq]
  exact combineP
    (isPolyTime_comp (isPolyTime_map isPolyTime_intToNat) isPolyTime_listSum)
    (isPolyTime_comp (isPolyTime_map (isPolyTime_comp isPolyTime_intNeg isPolyTime_intToNat)) isPolyTime_listSum)
    isPolyTime_pairToInt

lemma zipWith_eq_flatMap_zipIdx {α β γ : Type*} (f : α → β → γ) (d : β) (u : List α) (v : List β) :
    List.zipWith f u v =
      u.zipIdx.flatMap (fun p => if decide (p.2 < v.length) then [f p.1 (v[p.2]?.getD d)] else []) := by
  have hgen : ∀ (k : ℕ) (xs : List α),
      (xs.zipIdx k).flatMap (fun p => if decide (p.2 < v.length) then [f p.1 (v[p.2]?.getD d)] else []) =
        List.zipWith f xs (v.drop k) := by
    intro k xs
    induction xs generalizing k with
    | nil => simp
    | cons a rest ih =>
      rw [List.zipIdx_cons, List.flatMap_cons]
      by_cases hk : k < v.length
      · rw [if_pos (by simp [hk]), List.singleton_append, List.getElem?_eq_getElem hk, Option.getD_some,
          List.drop_eq_getElem_cons hk, List.zipWith_cons_cons, ih (k + 1)]
      · rw [if_neg (by simp [hk]), List.nil_append, List.drop_of_length_le (by omega), List.zipWith_nil_right]
        rw [ih (k + 1), List.drop_of_length_le (by omega), List.zipWith_nil_right]
  have h0 := hgen 0 u
  simpa using h0.symm

lemma isPolyTime_zipWithInt {f : ℤ × ℤ → ℤ} (hf : IsPolyTime f) :
    IsPolyTime (fun p : List ℤ × List ℤ => List.zipWith (fun a b => f (a, b)) p.1 p.2) := by
  have heq : (fun p : List ℤ × List ℤ => List.zipWith (fun a b => f (a, b)) p.1 p.2) =
      (fun p : List ℤ × List ℤ =>
        p.1.zipIdx.flatMap (fun q => if decide (q.2 < p.2.length) then [f (q.1, p.2[q.2]?.getD 0)] else [])) := by
    funext ⟨u, v⟩; exact zipWith_eq_flatMap_zipIdx (fun a b => f (a, b)) 0 u v
  rw [heq]
  exact isPolyTime_flatMapCtx
    (isPolyTime_comp isPolyTime_fst isPolyTime_zipIdx)
    (isPolyTime_ite
      (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_listLength)
        isPolyTime_ltNat)
      (isPolyTime_comp
        (isPolyTime_comp
          (isPolyTime_pair (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
            (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
              (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_listGetD (0 : ℤ))))
          hf)
        isPolyTime_singleton)
      (isPolyTime_const []))

lemma isPolyTime_dotInt : IsPolyTime (fun p : List ℤ × List ℤ => dotInt p.1 p.2) :=
  isPolyTime_comp (isPolyTime_zipWithInt isPolyTime_mulInt) isPolyTime_listSumInt

lemma isPolyTime_matVecInt : IsPolyTime (fun p : List (List ℤ) × List ℤ => matVecInt p.1 p.2) :=
  isPolyTime_mapCtx isPolyTime_fst
    (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_dotInt)

lemma isPolyTime_natSqrt : IsPolyTime Nat.sqrt := by
  let advance (n r p : ℕ) : ℕ := if decide ((r + p) * (r + p) ≤ n) then r + p else r
  have hBounded : ∀ (n : ℕ) (xs : List ℕ) (r : ℕ), r ≤ n.sqrt → xs.foldl (advance n) r ≤ n.sqrt := by
    intro n xs
    induction xs with
    | nil => intro r hr; exact hr
    | cons p xs ih =>
      intro r hr; rw [List.foldl_cons]; apply ih
      dsimp only [advance]; split_ifs with h
      · rw [decide_eq_true_eq] at h; exact Nat.le_sqrt.mpr h
      · exact hr
  have hDigits : ∀ (n k r : ℕ), r ≤ n.sqrt → n.sqrt < r + 2 ^ k →
      (revPows k).foldl (advance n) r = n.sqrt := by
    intro n k
    induction k with
    | zero => intro r lo hi; simp only [pow_zero] at hi; change r = n.sqrt; omega
    | succ k ih =>
      intro r lo hi
      rw [Nat.pow_succ] at hi
      rw [revPows.eq_def, List.foldl_cons]
      dsimp only [advance]
      split_ifs with h
      · rw [decide_eq_true_eq] at h; exact ih (r + 2 ^ k) (Nat.le_sqrt.mpr h) (by omega)
      · rw [decide_eq_true_eq] at h
        have hlt : n.sqrt < r + 2 ^ k := by
          by_contra hge; push Not at hge; exact h (Nat.le_sqrt.mp hge)
        exact ih r lo (by omega)
  have hCand : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2 + z.2) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_addNat
  have hStep : IsPolyTime (fun z : (ℕ × ℕ) × ℕ => advance z.1.1 z.1.2 z.2) :=
    isPolyTime_ite
      (combineP (combineP hCand hCand isPolyTime_mulNat)
        (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_leNat)
      hCand (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
  have hFold := isPolyTime_foldlCtx (init := fun _ : ℕ => 0) (isPolyTime_const 0) hStep Polynomial.X (by
    intro n used rest
    have hb := le_trans (hBounded n used 0 (Nat.zero_le _)) (Nat.sqrt_le_self n)
    have hlen := encodeNat_length_mono hb
    change (encodeNat (used.foldl (advance n) 0)).length ≤ _
    simp only [Polynomial.eval_X, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    omega)
  have hComp := combineP isPolyTime_id isPolyTime_powersDesc hFold
  convert hComp using 1
  funext n
  have hi := ofBitsLE_lt_two_pow (encodeNat n)
  rw [ofBitsLE_encodeNat] at hi
  exact (hDigits n (encodeNat n).length 0 (Nat.zero_le _)
    (by simpa using (Nat.sqrt_le_self n).trans_lt hi)).symm

lemma ofBitsLE_eq_foldl (bs : List Bool) :
    ofBitsLE bs = bs.reverse.foldl (fun acc b => acc + acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    rw [ofBitsLE, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> omega

lemma isPolyTime_ofBitsLE : IsPolyTime ofBitsLE := by
  have hStep : IsPolyTime (fun p : (Bool × ℕ) × Bool =>
      p.1.2 + p.1.2 + if p.2 then 1 else 0) :=
    combineP
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd)
        (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_addNat)
      (isPolyTime_ite isPolyTime_snd (isPolyTime_const 1) (isPolyTime_const 0))
      isPolyTime_addNat
  have hBound : ∀ (u : Bool) (done rem : List Bool),
      (bitEncode (done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0)).length ≤
        (Polynomial.X + Polynomial.C 1).eval (bitEncode (u, done ++ rem)).length := by
    intro u done rem
    have hVal : done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0 < 2 ^ done.length := by
      induction done using List.reverseRecOn with
      | nil => simp
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton,
          Nat.pow_succ]
        cases b <;> simp <;> omega
    have hLen : (encodeNat (done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0)).length ≤ done.length := by
      by_cases h0 : done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0 = 0
      · rw [h0]; simp [encodeNat_zero]
      · have hcan := encodeNat_canonical (done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0)
        rcases hcan with hnil | hlast
        · have := ofBitsLE_encodeNat (done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0)
          rw [hnil, ofBitsLE] at this; exact absurd this.symm h0
        · have hge := two_pow_pred_le_of_getLast_true hlast
          rw [ofBitsLE_encodeNat] at hge
          have hlt := lt_of_le_of_lt hge hVal
          have hlt2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
          have hpos : 0 < (encodeNat (done.foldl (fun acc b => acc + acc + if b then 1 else 0) 0)).length :=
            List.length_pos_iff.mpr (by intro he; rw [he] at hlast; simp at hlast)
          omega
    have hN : done.length ≤ (bitEncode (u, done ++ rem)).length := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [FPBridge.bitEncode_pair_len]; simp at h1; omega
    change (encodeNat _).length ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  have hFold := isPolyTime_foldlCtx (isPolyTime_const 0) hStep (Polynomial.X + Polynomial.C 1) hBound
  have heq : ofBitsLE = fun bs => bs.reverse.foldl (fun acc b => acc + acc + if b then 1 else 0) 0 :=
    funext ofBitsLE_eq_foldl
  rw [heq]
  exact combineP (isPolyTime_const false) isPolyTime_reverse hFold

lemma isPolyTime_encodeNat : IsPolyTime encodeNat := by
  have heq : encodeNat = fun n => (encodeNat n).reverse.reverse := by funext n; simp
  rw [heq]
  exact isPolyTime_comp isPolyTime_bitsMSB isPolyTime_reverse

lemma isPolyTime_frame : IsPolyTime frame := by
  have heq : frame = fun x : List Bool => (x.map (fun _ => true) ++ [false]) ++ x := by
    funext x; simp [frame]
  rw [heq]
  exact combineP
    (combineP (isPolyTime_map (isPolyTime_const true)) (isPolyTime_const [false]) isPolyTime_append)
    isPolyTime_id isPolyTime_append

def encIntSimple (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

def decIntSimple (bs : List Bool) : ℤ :=
  if bs.isEmpty then 0
  else if bs.headD false then -((ofBitsLE bs.tail : ℕ) : ℤ)
  else ((ofBitsLE bs.tail : ℕ) : ℤ)

lemma decIntSimple_encIntSimple (z : ℤ) : decIntSimple (encIntSimple z) = z := by
  unfold decIntSimple encIntSimple
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
    ofBitsLE_encodeNat]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]; omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma isPolyTime_encIntSimple : IsPolyTime encIntSimple :=
  combineP
    (combineP isPolyTime_id (isPolyTime_const (0 : ℤ)) isPolyTime_ltInt)
    (isPolyTime_comp isPolyTime_intNatAbs isPolyTime_encodeNat)
    isPolyTime_cons

lemma isPolyTime_decIntSimple : IsPolyTime decIntSimple :=
  isPolyTime_ite isPolyTime_isEmpty (isPolyTime_const (0 : ℤ))
    (isPolyTime_ite (isPolyTime_headD false)
      (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_tail isPolyTime_ofBitsLE) isPolyTime_intOfNat)
        isPolyTime_intNeg)
      (isPolyTime_comp (isPolyTime_comp isPolyTime_tail isPolyTime_ofBitsLE) isPolyTime_intOfNat))

def encIntVec (xs : List ℤ) : List Bool :=
  xs.flatMap (fun z => frame (encIntSimple z))

lemma isPolyTime_encIntVec : IsPolyTime encIntVec :=
  isPolyTime_flatMapCtx isPolyTime_id
    (isPolyTime_comp isPolyTime_snd (isPolyTime_comp isPolyTime_encIntSimple isPolyTime_frame))

lemma encIntVec_length_le (xs : List ℤ) (E : ℕ) (hB : ∀ z ∈ xs, z.natAbs ≤ 2 ^ E) :
    (encIntVec xs).length ≤ xs.length * (2 * E + 7) := by
  induction xs with
  | nil => simp [encIntVec]
  | cons a rest ih =>
    rw [encIntVec, List.flatMap_cons, List.length_append]
    have ha : a.natAbs ≤ 2 ^ E := hB a (List.mem_cons_self ..)
    have hlen : (encodeNat a.natAbs).length ≤ E + 1 := by
      have hmono := encodeNat_length_mono ha
      rw [encodeNat_two_pow] at hmono; simpa using hmono
    have hfr : (frame (encIntSimple a)).length ≤ 2 * E + 7 := by
      simp only [frame, encIntSimple, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    have hrest := ih (fun z hz => hB z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, Nat.succ_mul]
    change (frame (encIntSimple a)).length + (encIntVec rest).length ≤ _
    omega

def decIntVec (dummy w : List Bool) : List ℤ :=
  (dummy.foldl (fun st _ =>
    let p := unframe st.2
    (st.1 ++ [decIntSimple p.1], p.2)) ([], w)).1

lemma decIntVec_encIntVec_append (xs : List ℤ) (pad : List Bool) :
    decIntVec (List.replicate xs.length true) (encIntVec xs ++ pad) = xs := by
  have hgen : ∀ (acc : List ℤ) (ys : List ℤ),
      ((List.replicate ys.length true).foldl (fun st _ =>
        let p := unframe st.2
        (st.1 ++ [decIntSimple p.1], p.2)) (acc, encIntVec ys ++ pad)).1 = acc ++ ys := by
    intro acc ys
    induction ys generalizing acc with
    | nil => simp
    | cons a rest ih =>
      rw [List.length_cons, List.replicate_succ, List.foldl_cons]
      simp only [encIntVec, List.flatMap_cons, List.append_assoc, unframe_frame_append,
        decIntSimple_encIntSimple]
      have h1 := ih (acc ++ [a])
      simpa [encIntVec, List.append_assoc] using h1
  unfold decIntVec; simpa using hgen [] xs

lemma bitEncode_int_len_le (z : ℤ) (E : ℕ) (hE : (encodeNat z.natAbs).length ≤ E) :
    (bitEncode z).length ≤ 3 * E + 1 := by
  change (bitEncode (z.toNat, (-z).toNat)).length ≤ 3 * E + 1
  rw [FPBridge.bitEncode_pair_len]
  have h1 : (encodeNat z.toNat).length ≤ E :=
    le_trans (encodeNat_length_mono (by omega : z.toNat ≤ z.natAbs)) hE
  have h2 : (encodeNat (-z).toNat).length ≤ E :=
    le_trans (encodeNat_length_mono (by omega : (-z).toNat ≤ z.natAbs)) hE
  change 2 * (encodeNat z.toNat).length + 1 + (encodeNat (-z).toNat).length ≤ 3 * E + 1
  omega

lemma bitEncode_list_bound {α : Type} [BitstringEncoding α] (xs : List α) (B : ℕ)
    (hB : ∀ x ∈ xs, (bitEncode x).length ≤ B) :
    (bitEncode xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a rest ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    omega

lemma isPolyTime_decIntVec : IsPolyTime (fun p : List Bool × List Bool => decIntVec p.1 p.2) := by
  let stepFn := fun (st : List ℤ × List Bool) (_ : Bool) =>
    let p := unframe st.2; (st.1 ++ [decIntSimple p.1], p.2)
  have hStep : IsPolyTime (fun q : (List Bool × (List ℤ × List Bool)) × Bool => stepFn q.1.2 q.2) := by
    let α := (List Bool × (List ℤ × List Bool)) × Bool
    have hSt : IsPolyTime (fun q : α => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hAcc : IsPolyTime (fun q : α => q.1.2.1) := isPolyTime_comp hSt isPolyTime_fst
    have hP : IsPolyTime (fun q : α => unframe q.1.2.2) :=
      isPolyTime_comp (isPolyTime_comp hSt isPolyTime_snd) isPolyTime_unframe
    have hNew : IsPolyTime (fun q : α => [decIntSimple (unframe q.1.2.2).1]) :=
      isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hP isPolyTime_fst) isPolyTime_decIntSimple)
        isPolyTime_singleton
    exact isPolyTime_pair (combineP hAcc hNew isPolyTime_append) (isPolyTime_comp hP isPolyTime_snd)
  let Pbound : Polynomial ℕ := Polynomial.C 20 * (Polynomial.X + Polynomial.C 2) ^ 2
  have hBound : ∀ (w : List Bool) (done rem : List Bool),
      (bitEncode (done.foldl stepFn ([], w))).length ≤
        Pbound.eval (bitEncode (w, done ++ rem)).length := by
    intro w done rem
    have hInv : ∀ (d : List Bool),
        let st := d.foldl stepFn ([], w)
        st.1.length = d.length ∧ st.2.length ≤ w.length ∧
        (∀ z ∈ st.1, (encodeNat z.natAbs).length ≤ w.length) := by
      intro d
      induction d using List.reverseRecOn with
      | nil => simp
      | append_singleton pref b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        set st := pref.foldl stepFn ([], w)
        obtain ⟨h1, h2, h3⟩ := ih
        have hun := unframe_len_le st.2
        refine ⟨by simp [stepFn, h1], le_trans hun.2 h2, ?_⟩
        intro z hz
        simp only [stepFn, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz1 | rfl
        · exact h3 z hz1
        · have htail : (unframe st.2).1.tail.length ≤ w.length := by
            have := List.length_tail (l := (unframe st.2).1); omega
          have hlt : ofBitsLE (unframe st.2).1.tail < 2 ^ (unframe st.2).1.tail.length :=
            ofBitsLE_lt_two_pow _
          have habs : (decIntSimple (unframe st.2).1).natAbs ≤ ofBitsLE (unframe st.2).1.tail := by
            unfold decIntSimple; split_ifs <;> simp
          have hlt2 : (decIntSimple (unframe st.2).1).natAbs < 2 ^ w.length :=
            lt_of_le_of_lt habs (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) htail))
          by_cases hz0 : (decIntSimple (unframe st.2).1).natAbs = 0
          · rw [hz0]; simp [encodeNat_zero]
          · rcases encodeNat_canonical (decIntSimple (unframe st.2).1).natAbs with hnil | hlast
            · have := ofBitsLE_encodeNat (decIntSimple (unframe st.2).1).natAbs
              rw [hnil, ofBitsLE] at this; exact absurd this.symm hz0
            · have hge := two_pow_pred_le_of_getLast_true hlast
              rw [ofBitsLE_encodeNat] at hge
              have hlt3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hge hlt2)
              have hpos : 0 < (encodeNat (decIntSimple (unframe st.2).1).natAbs).length :=
                List.length_pos_iff.mpr (by intro he; rw [he] at hlast; simp at hlast)
              omega
    obtain ⟨hL, hW, hZ⟩ := hInv done
    set st := done.foldl stepFn ([], w)
    set N := (bitEncode (w, done ++ rem)).length
    have hNw : w.length ≤ N := by
      have h1 := list_length_le_bitEncode_length w
      simp only [N, FPBridge.bitEncode_pair_len]; omega
    have hNd : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      simp only [N, FPBridge.bitEncode_pair_len, List.length_append] at h1 ⊢; omega
    have hListB : (bitEncode st.1).length ≤ N * (6 * N + 3) := by
      have h1 := bitEncode_list_bound st.1 (3 * w.length + 1) (fun z hz => bitEncode_int_len_le z w.length (hZ z hz))
      rw [hL] at h1
      calc (bitEncode st.1).length ≤ done.length * (2 * (3 * w.length + 1) + 1) := h1
        _ ≤ N * (6 * N + 3) := Nat.mul_le_mul hNd (by omega)
    have hPair : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + 3 * st.2.length := by
      rcases st with ⟨a, b⟩; simp [FPBridge.bitEncode_pair_len, FPBridge.bitEncode_listBool_len]
    have hEv : Pbound.eval N = 20 * (N + 2) ^ 2 := by simp [Pbound]
    change (bitEncode st).length ≤ Pbound.eval N
    rw [hPair, hEv]
    nlinarith
  have hFold := isPolyTime_foldlCtx (init := fun w : List Bool => (([] : List ℤ), w))
    (isPolyTime_pair (isPolyTime_const []) isPolyTime_id) hStep Pbound hBound
  exact isPolyTime_comp (combineP isPolyTime_snd isPolyTime_fst hFold) isPolyTime_fst

/-! ### 3C. Degree-2 Feature List `phiVecList` and Ellipsoid `IsPolyTime` -/

def phiVecList (x : List Bool) : List ℤ :=
  [(1 : ℤ)] ++ x.map (fun b => if b then (1 : ℤ) else 0) ++
    x.flatMap (fun bi => x.map (fun bj => if bi && bj then (1 : ℤ) else 0))

lemma phiVecList_length (x : List Bool) : (phiVecList x).length = featDim x.length := by
  unfold phiVecList featDim
  rw [List.length_append, List.length_append, List.length_singleton, List.length_map,
    flatMap_constLen_length _ _ x.length (fun _ _ => by simp)]

lemma phiVecList_ofFn_getElem? {n : ℕ} (x : Cube n) (k : Fin (featDim n)) :
    (phiVecList (List.ofFn x))[k.val]?.getD 0 = phiVec n x k := by
  unfold phiVecList phiVec
  have h1len : ([(1 : ℤ)] ++ (List.ofFn x).map (fun b => if b then (1 : ℤ) else 0)).length = 1 + n := by
    simp [List.length_ofFn]; omega
  by_cases h0 : k.val = 0
  · simp [h0]
  · by_cases h1 : k.val < 1 + n
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_singleton, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega : k.val - 1 < (List.ofFn x).length),
        List.getElem_ofFn, Option.map_some, Option.getD_some, h0, h1, ↓reduceDIte]
    · rw [List.getElem?_append_right (by omega), h1len]
      have hflat : (List.ofFn x).flatMap (fun bi => (List.ofFn x).map (fun bj => if bi && bj then (1 : ℤ) else 0)) =
          (List.range n).flatMap (fun i =>
            if hi : i < n then (List.ofFn x).map (fun bj => if x ⟨i, hi⟩ && bj then (1 : ℤ) else 0) else []) := by
        have hof : List.ofFn x = (List.range n).map (fun i => if hi : i < n then x ⟨i, hi⟩ else false) := by
          apply List.ext_getElem
          · simp [List.length_ofFn]
          · intro i hi1 hi2
            simp only [List.length_ofFn] at hi1
            simp [List.getElem_ofFn, hi1]
        conv_lhs => arg 2; rw [hof]
        rw [List.flatMap_map]
        apply List.flatMap_congr; intro i hi; rw [List.mem_range] at hi; simp [hi]
      rw [hflat]
      have hlt2 : k.val - (1 + n) < n * n := by have := k.isLt; unfold featDim at this; omega
      have hn : 0 < n := by
        by_contra hn0; have hn' : n = 0 := by omega
        have : n * n = 0 := by rw [hn']
        omega
      let t := k.val - (1 + n)
      have hti : t / n < n := Nat.div_lt_of_lt_mul hlt2
      have htj : t % n < n := Nat.mod_lt t hn
      have hdm : t / n * n + t % n = t := by rw [mul_comm]; exact Nat.div_add_mod t n
      have hblk : ∀ i < n, (if hi : i < n then (List.ofFn x).map (fun bj => if x ⟨i, hi⟩ && bj then (1 : ℤ) else 0) else []).length = n := by
        intro i hi; simp [hi, List.length_ofFn]
      have hget := flatMap_range_getElem? n n
        (fun i => if hi : i < n then (List.ofFn x).map (fun bj => if x ⟨i, hi⟩ && bj then (1 : ℤ) else 0) else [])
        hblk hti htj
      change ((List.range n).flatMap _)[t]?.getD 0 = _
      rw [← hdm, hget, dif_pos hti, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact htj), List.getElem_ofFn,
        Option.map_some, Option.getD_some]
      simp only [h0, h1, ↓reduceDIte, t, hti, htj]

lemma isPolyTime_phiVecList : IsPolyTime phiVecList := by
  have hLin : IsPolyTime (fun x : List Bool => x.map (fun b => if b then (1 : ℤ) else 0)) :=
    isPolyTime_map (isPolyTime_ite isPolyTime_id (isPolyTime_const (1 : ℤ)) (isPolyTime_const (0 : ℤ)))
  have hQuad : IsPolyTime (fun x : List Bool =>
      x.flatMap (fun bi => x.map (fun bj => if bi && bj then (1 : ℤ) else 0))) :=
    isPolyTime_flatMapCtx isPolyTime_id
      (isPolyTime_mapCtx isPolyTime_fst
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_and)
          (isPolyTime_const (1 : ℤ)) (isPolyTime_const (0 : ℤ))))
  exact combineP (combineP (isPolyTime_const [(1 : ℤ)]) hLin isPolyTime_append) hQuad isPolyTime_append

def ellipsoidStepIntAux (dIdx : List ℕ) (D S Mcap : ℕ) (V : List (List ℤ))
    (st : List ℤ × List (List ℤ)) : List ℤ × List (List ℤ) :=
  let X := st.1
  let M := st.2
  let viols := V.flatMap (fun v => if decide (dotInt X v ≤ 0) then [v] else [])
  if viols.isEmpty then st
  else
    let v := viols.headD []
    let Mv := matVecInt M v
    let Q := dotInt v Mv
    let qMin : ℤ := ((S / (4 * D * D) : ℕ) : ℤ)
    if decide (Q < qMin) || decide (Q ≤ 0) then st
    else
      let α := Nat.sqrt (Q.toNat * S)
      if decide (α = 0) then st
      else
        let g : List ℤ := Mv.map (fun val => divIntPos (val * (S : ℤ)) α)
        let X' : List ℤ := List.zipWith (fun xi gi => xi + divIntPos gi (D + 1)) X g
        let c1 : ℤ := ((12 * D * D + 1 : ℕ) : ℤ) * ((D * D : ℕ) : ℤ)
        let den : ℕ := 12 * D * D * (D * D - 1) * (D + 1) * S
        let M' : List (List ℤ) :=
          dIdx.map (fun i =>
            let row := M[i]?.getD []
            let gi := g[i]?.getD 0
            dIdx.map (fun j =>
              let mij := row[j]?.getD 0
              let gj := g[j]?.getD 0
              let num := c1 * ((((D + 1) * S : ℕ) : ℤ) * mij - 2 * gi * gj)
              divIntPos num den))
        let okX := listAll (X'.map (fun z => decide (z.natAbs ≤ Mcap)))
        let okM := listAll (M'.map (fun row => listAll (row.map (fun z => decide (z.natAbs ≤ Mcap)))))
        if okX && okM then (X', M') else st

lemma listAll_eq_all (bs : List Bool) : listAll bs = bs.all id := by
  have hgen : ∀ (init : Bool) (xs : List Bool), xs.foldl (fun acc b => acc && b) init = (init && xs.all id) := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons b rest ih => rw [List.foldl_cons, ih, List.all_cons]; cases init <;> cases b <;> simp
  simpa [listAll] using hgen true bs

lemma listAll_map_eq_all {α : Type*} (xs : List α) (p : α → Bool) :
    listAll (xs.map p) = xs.all p := by
  rw [listAll_eq_all, List.all_map]; rfl

lemma filter_eq_flatMap_ite {α : Type*} (xs : List α) (p : α → Bool) :
    xs.filter p = xs.flatMap (fun x => if p x then [x] else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.filter_cons, List.flatMap_cons]
    cases h : p a <;> simp [ih]

lemma ellipsoidStepIntAux_eq (D S Mcap : ℕ) (V : List (List ℤ)) (st : List ℤ × List (List ℤ)) :
    ellipsoidStepIntAux (List.range D) D S Mcap V st = ellipsoidStepInt D S Mcap V st := by
  unfold ellipsoidStepIntAux ellipsoidStepInt
  dsimp only
  rw [← filter_eq_flatMap_ite]
  cases h : V.filter (fun v => decide (dotInt st.1 v ≤ 0)) with
  | nil => simp
  | cons v vs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    simp only [listAll_map_eq_all]
    rfl

def initEllipsoidIntAux (dIdx : List ℕ) (r0SqS : ℤ) : List ℤ × List (List ℤ) :=
  (dIdx.map (fun _ => (0 : ℤ)),
   dIdx.map (fun i => dIdx.map (fun j => if decide (i = j) then r0SqS else 0)))

lemma initEllipsoidIntAux_eq (D S : ℕ) :
    initEllipsoidIntAux (List.range D) ((2 ^ (6 * D * D) * S : ℕ) : ℤ) = initEllipsoidInt D S := by
  unfold initEllipsoidIntAux initEllipsoidInt
  congr 1; simp

def ellipsoidRunIntAux (dIdx : List ℕ) (D S Mcap : ℕ) (r0SqS : ℤ) (V : List (List ℤ))
    (stepsFuel : List Bool) : List ℤ × List (List ℤ) :=
  stepsFuel.foldl (fun st _ => ellipsoidStepIntAux dIdx D S Mcap V st) (initEllipsoidIntAux dIdx r0SqS)

lemma ellipsoidRunIntAux_eq (D S Mcap : ℕ) (V : List (List ℤ)) (steps : ℕ) :
    ellipsoidRunIntAux (List.range D) D S Mcap ((2 ^ (6 * D * D) * S : ℕ) : ℤ) V
      (List.replicate steps true) = ellipsoidRunInt D S Mcap V steps := by
  unfold ellipsoidRunIntAux ellipsoidRunInt
  rw [initEllipsoidIntAux_eq]
  have hfn : (fun st (_ : Bool) => ellipsoidStepIntAux (List.range D) D S Mcap V st) =
      (fun st (_ : Bool) => ellipsoidStepInt D S Mcap V st) := by
    funext st _; exact ellipsoidStepIntAux_eq D S Mcap V st
  rw [hfn]

abbrev EllCtx := ((List ℕ × (ℕ × ℕ)) × (ℕ × ℤ)) × List (List ℤ)

lemma isPolyTime_ellipsoidStepIntAux :
    IsPolyTime (fun p : EllCtx × (List ℤ × List (List ℤ)) =>
      ellipsoidStepIntAux p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.2 p.2) := by
  let α := EllCtx × (List ℤ × List (List ℤ))
  have hCtx : IsPolyTime (fun p : α => p.1) := isPolyTime_fst
  have hdIdx : IsPolyTime (fun p : α => p.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hD : IsPolyTime (fun p : α => p.1.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hS : IsPolyTime (fun p : α => p.1.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hMcap : IsPolyTime (fun p : α => p.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hCtx isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hV : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp hCtx isPolyTime_snd
  have hSt : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
  have hX : IsPolyTime (fun p : α => p.2.1) := isPolyTime_comp hSt isPolyTime_fst
  have hM : IsPolyTime (fun p : α => p.2.2) := isPolyTime_comp hSt isPolyTime_snd
  have hViols : IsPolyTime (fun p : α => p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])) :=
    isPolyTime_flatMapCtx hV
      (isPolyTime_ite
        (combineP (combineP (isPolyTime_comp isPolyTime_fst hX) isPolyTime_snd isPolyTime_dotInt)
          (isPolyTime_const (0 : ℤ)) isPolyTime_leInt)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const []))
  have hv : IsPolyTime (fun p : α =>
      (p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []) :=
    isPolyTime_comp hViols (isPolyTime_headD [])
  have hMv : IsPolyTime (fun p : α =>
      matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])) :=
    combineP hM hv isPolyTime_matVecInt
  have hQ : IsPolyTime (fun p : α =>
      dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
        (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))) :=
    combineP hv hMv isPolyTime_dotInt
  have hD2 : IsPolyTime (fun p : α => p.1.1.1.2.1 * p.1.1.1.2.1) := combineP hD hD isPolyTime_mulNat
  have hQmin : IsPolyTime (fun p : α => ((p.1.1.1.2.2 / (4 * p.1.1.1.2.1 * p.1.1.1.2.1) : ℕ) : ℤ)) :=
    isPolyTime_comp
      (combineP hS (combineP (combineP (isPolyTime_const 4) hD isPolyTime_mulNat) hD isPolyTime_mulNat) isPolyTime_divNat)
      isPolyTime_intOfNat
  have hAlpha : IsPolyTime (fun p : α =>
      Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
        (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
        p.1.1.1.2.2)) :=
    isPolyTime_comp (combineP (isPolyTime_comp hQ isPolyTime_intToNat) hS isPolyTime_mulNat) isPolyTime_natSqrt
  have hg : IsPolyTime (fun p : α =>
      (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
        (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
          (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
            (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
            p.1.1.1.2.2)))) :=
    isPolyTime_mapCtx hMv
      (combineP
        (combineP isPolyTime_snd (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hS) isPolyTime_intOfNat) isPolyTime_mulInt)
        (isPolyTime_comp isPolyTime_fst hAlpha)
        isPolyTime_divIntPos)
  have hX' : IsPolyTime (fun p : α =>
      List.zipWith (fun xi gi => xi + divIntPos gi (p.1.1.1.2.1 + 1)) p.2.1
        ((matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
          (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
            (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
              (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
              p.1.1.1.2.2))))) := by
    have hEq : (fun p : α =>
        List.zipWith (fun xi gi => xi + divIntPos gi (p.1.1.1.2.1 + 1)) p.2.1
          ((matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
            (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
              (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
                (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
                p.1.1.1.2.2))))) =
        (fun p : α =>
          p.2.1.zipIdx.flatMap (fun q =>
            let g := (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
              (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
                (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
                  (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
                  p.1.1.1.2.2)))
            if decide (q.2 < g.length) then [q.1 + divIntPos (g[q.2]?.getD 0) (p.1.1.1.2.1 + 1)] else [])) := by
      funext p; exact zipWith_eq_flatMap_zipIdx _ 0 _ _
    rw [hEq]
    exact isPolyTime_flatMapCtx
      (isPolyTime_comp hX isPolyTime_zipIdx)
      (isPolyTime_ite
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_snd)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hg) isPolyTime_listLength) isPolyTime_ltNat)
        (isPolyTime_comp
          (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_fst)
            (combineP
              (combineP (isPolyTime_comp isPolyTime_fst hg)
                (isPolyTime_comp isPolyTime_snd isPolyTime_snd) (isPolyTime_listGetD (0 : ℤ)))
              (combineP (isPolyTime_comp isPolyTime_fst hD) (isPolyTime_const 1) isPolyTime_addNat)
              isPolyTime_divIntPos)
            isPolyTime_addInt)
          isPolyTime_singleton)
        (isPolyTime_const []))
  have hc1 : IsPolyTime (fun p : α => ((12 * p.1.1.1.2.1 * p.1.1.1.2.1 + 1 : ℕ) : ℤ) * ((p.1.1.1.2.1 * p.1.1.1.2.1 : ℕ) : ℤ)) :=
    combineP
      (isPolyTime_comp
        (combineP (combineP (combineP (isPolyTime_const 12) hD isPolyTime_mulNat) hD isPolyTime_mulNat)
          (isPolyTime_const 1) isPolyTime_addNat)
        isPolyTime_intOfNat)
      (isPolyTime_comp hD2 isPolyTime_intOfNat)
      isPolyTime_mulInt
  have hden : IsPolyTime (fun p : α =>
      12 * p.1.1.1.2.1 * p.1.1.1.2.1 * (p.1.1.1.2.1 * p.1.1.1.2.1 - 1) * (p.1.1.1.2.1 + 1) * p.1.1.1.2.2) :=
    combineP
      (combineP
        (combineP
          (combineP (combineP (isPolyTime_const 12) hD isPolyTime_mulNat) hD isPolyTime_mulNat)
          (combineP hD2 (isPolyTime_const 1) isPolyTime_subNat)
          isPolyTime_mulNat)
        (combineP hD (isPolyTime_const 1) isPolyTime_addNat)
        isPolyTime_mulNat)
      hS isPolyTime_mulNat
  have hD1S : IsPolyTime (fun p : α => ((((p.1.1.1.2.1 + 1) * p.1.1.1.2.2 : ℕ) : ℤ))) :=
    isPolyTime_comp (combineP (combineP hD (isPolyTime_const 1) isPolyTime_addNat) hS isPolyTime_mulNat)
      isPolyTime_intOfNat
  have hM' : IsPolyTime (fun p : α =>
      let g := (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
        (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
          (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
            (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
            p.1.1.1.2.2)))
      let c1 := ((12 * p.1.1.1.2.1 * p.1.1.1.2.1 + 1 : ℕ) : ℤ) * ((p.1.1.1.2.1 * p.1.1.1.2.1 : ℕ) : ℤ)
      let den := 12 * p.1.1.1.2.1 * p.1.1.1.2.1 * (p.1.1.1.2.1 * p.1.1.1.2.1 - 1) * (p.1.1.1.2.1 + 1) * p.1.1.1.2.2
      p.1.1.1.1.map (fun i =>
        let row := p.2.2[i]?.getD []
        let gi := g[i]?.getD 0
        p.1.1.1.1.map (fun j =>
          let mij := row[j]?.getD 0
          let gj := g[j]?.getD 0
          let num := c1 * ((((p.1.1.1.2.1 + 1) * p.1.1.1.2.2 : ℕ) : ℤ) * mij - 2 * gi * gj)
          divIntPos num den))) := by
    let β := (α × ℕ) × ℕ
    have hP : IsPolyTime (fun q : β => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hI : IsPolyTime (fun q : β => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hJ : IsPolyTime (fun q : β => q.2) := isPolyTime_snd
    have hRow : IsPolyTime (fun q : β => (q.1.1.2.2)[q.1.2]?.getD []) :=
      combineP (isPolyTime_comp hP hM) hI (isPolyTime_listGetD [])
    have hMij : IsPolyTime (fun q : β => ((q.1.1.2.2)[q.1.2]?.getD [])[q.2]?.getD 0) :=
      combineP hRow hJ (isPolyTime_listGetD (0 : ℤ))
    have hGi : IsPolyTime (fun q : β =>
        ((matVecInt q.1.1.2.2 ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD [])).map
          (fun val => divIntPos (val * (q.1.1.1.1.1.2.2 : ℤ))
            (Nat.sqrt ((dotInt ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD [])
              (matVecInt q.1.1.2.2 ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
              q.1.1.1.1.1.2.2))))[q.1.2]?.getD 0) :=
      combineP (isPolyTime_comp hP hg) hI (isPolyTime_listGetD (0 : ℤ))
    have hGj : IsPolyTime (fun q : β =>
        ((matVecInt q.1.1.2.2 ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD [])).map
          (fun val => divIntPos (val * (q.1.1.1.1.1.2.2 : ℤ))
            (Nat.sqrt ((dotInt ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD [])
              (matVecInt q.1.1.2.2 ((q.1.1.1.2.flatMap (fun v => if decide (dotInt q.1.1.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
              q.1.1.1.1.1.2.2))))[q.2]?.getD 0) :=
      combineP (isPolyTime_comp hP hg) hJ (isPolyTime_listGetD (0 : ℤ))
    have hNum := combineP (isPolyTime_comp hP hc1)
      (combineP
        (combineP (isPolyTime_comp hP hD1S) hMij isPolyTime_mulInt)
        (combineP (combineP (isPolyTime_const (2 : ℤ)) hGi isPolyTime_mulInt) hGj isPolyTime_mulInt)
        isPolyTime_subInt)
      isPolyTime_mulInt
    have hEntry := combineP hNum (isPolyTime_comp hP hden) isPolyTime_divIntPos
    have hInner := isPolyTime_mapCtx (isPolyTime_comp (isPolyTime_fst (β := ℕ)) hdIdx) hEntry
    exact isPolyTime_mapCtx hdIdx hInner
  have hOkX : IsPolyTime (fun p : α =>
      listAll ((List.zipWith (fun xi gi => xi + divIntPos gi (p.1.1.1.2.1 + 1)) p.2.1
        ((matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
          (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
            (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
              (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
              p.1.1.1.2.2))))).map (fun z => decide (z.natAbs ≤ p.1.1.2.1)))) :=
    isPolyTime_comp
      (isPolyTime_mapCtx hX'
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_intNatAbs)
          (isPolyTime_comp isPolyTime_fst hMcap) isPolyTime_leNat))
      isPolyTime_listAll
  have hOkM : IsPolyTime (fun p : α =>
      let g := (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])).map
        (fun val => divIntPos (val * (p.1.1.1.2.2 : ℤ))
          (Nat.sqrt ((dotInt ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD [])
            (matVecInt p.2.2 ((p.1.2.flatMap (fun v => if decide (dotInt p.2.1 v ≤ 0) then [v] else [])).headD []))).toNat *
            p.1.1.1.2.2)))
      let c1 := ((12 * p.1.1.1.2.1 * p.1.1.1.2.1 + 1 : ℕ) : ℤ) * ((p.1.1.1.2.1 * p.1.1.1.2.1 : ℕ) : ℤ)
      let den := 12 * p.1.1.1.2.1 * p.1.1.1.2.1 * (p.1.1.1.2.1 * p.1.1.1.2.1 - 1) * (p.1.1.1.2.1 + 1) * p.1.1.1.2.2
      let M' := p.1.1.1.1.map (fun i =>
        let row := p.2.2[i]?.getD []
        let gi := g[i]?.getD 0
        p.1.1.1.1.map (fun j =>
          let mij := row[j]?.getD 0
          let gj := g[j]?.getD 0
          let num := c1 * ((((p.1.1.1.2.1 + 1) * p.1.1.1.2.2 : ℕ) : ℤ) * mij - 2 * gi * gj)
          divIntPos num den))
      listAll (M'.map (fun row => listAll (row.map (fun z => decide (z.natAbs ≤ p.1.1.2.1)))))) :=
    isPolyTime_comp
      (isPolyTime_mapCtx hM'
        (isPolyTime_comp
          (isPolyTime_mapCtx isPolyTime_snd
            (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_intNatAbs)
              (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) hMcap) isPolyTime_leNat))
          isPolyTime_listAll))
      isPolyTime_listAll
  exact isPolyTime_ite (isPolyTime_comp hViols isPolyTime_isEmpty) hSt
    (isPolyTime_ite
      (combineP (combineP hQ hQmin isPolyTime_ltInt) (combineP hQ (isPolyTime_const (0 : ℤ)) isPolyTime_leInt) isPolyTime_or)
      hSt
      (isPolyTime_ite (combineP hAlpha (isPolyTime_const 0) isPolyTime_eqNat) hSt
        (isPolyTime_ite (combineP hOkX hOkM isPolyTime_and) (isPolyTime_pair hX' hM') hSt)))

lemma isPolyTime_initEllipsoidIntAux :
    IsPolyTime (fun p : List ℕ × ℤ => initEllipsoidIntAux p.1 p.2) :=
  isPolyTime_pair
    (isPolyTime_comp isPolyTime_fst (isPolyTime_map (isPolyTime_const (0 : ℤ))))
    (isPolyTime_mapCtx isPolyTime_fst
      (isPolyTime_mapCtx (isPolyTime_comp isPolyTime_fst isPolyTime_fst)
        (isPolyTime_ite
          (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd isPolyTime_eqNat)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          (isPolyTime_const (0 : ℤ)))))

lemma isPolyTime_ellipsoidRunIntAux :
    IsPolyTime (fun p : EllCtx × List Bool =>
      ellipsoidRunIntAux p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
  have hInit : IsPolyTime (fun ctx : EllCtx => initEllipsoidIntAux ctx.1.1.1 ctx.1.2.2) :=
    isPolyTime_comp
      (isPolyTime_pair
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst)
        (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_initEllipsoidIntAux
  have hStep : IsPolyTime (fun q : (EllCtx × (List ℤ × List (List ℤ))) × Bool =>
      ellipsoidStepIntAux q.1.1.1.1.1 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.1.1.1.2.1 q.1.1.2 q.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_ellipsoidStepIntAux
  let Pbound : Polynomial ℕ := Polynomial.C 100 * (Polynomial.X + Polynomial.C 2) ^ 3
  refine isPolyTime_foldlCtx hInit hStep Pbound (fun ctx done rem => ?_)
  rcases ctx with ⟨⟨⟨dIdx, D, S⟩, Mcap, r0SqS⟩, V⟩
  let B := max Mcap r0SqS.natAbs
  have hInv : ∀ (d : List Bool),
      let st := d.foldl (fun st _ => ellipsoidStepIntAux dIdx D S Mcap V st) (initEllipsoidIntAux dIdx r0SqS)
      st.1.length ≤ dIdx.length ∧ st.2.length = dIdx.length ∧
      (∀ row ∈ st.2, row.length = dIdx.length) ∧
      (∀ z ∈ st.1, z.natAbs ≤ B) ∧
      (∀ row ∈ st.2, ∀ z ∈ row, z.natAbs ≤ B) := by
    intro d
    induction d using List.reverseRecOn with
    | nil =>
      refine ⟨by simp [initEllipsoidIntAux], by simp [initEllipsoidIntAux], ?_, ?_, ?_⟩
      · intro row hrow; rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩; simp
      · intro z hz; rcases List.mem_map.mp hz with ⟨i, _, rfl⟩; simp
      · intro row hrow z hz
        rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hz with ⟨j, _, rfl⟩
        split_ifs <;> simp [B]
    | append_singleton pref b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hst : pref.foldl (fun st _ => ellipsoidStepIntAux dIdx D S Mcap V st)
          (initEllipsoidIntAux dIdx r0SqS) = st at ih ⊢
      unfold ellipsoidStepIntAux; dsimp only
      split_ifs with h1 h2 h3 h4
      · exact ih
      · exact ih
      · exact ih
      · simp only [Bool.and_eq_true, listAll_map_eq_all, List.all_eq_true] at h4
        refine ⟨?_, by simp, ?_, ?_, ?_⟩
        · simp only [List.length_zipWith]; exact le_trans (Nat.min_le_left _ _) ih.1
        · intro row hrow; rcases List.mem_map.mp hrow with ⟨i, _, rfl⟩; simp
        · intro z hz; exact le_trans (decide_eq_true_eq.mp (h4.1 z hz)) (le_max_left _ _)
        · intro row hrow z hz; exact le_trans (decide_eq_true_eq.mp (h4.2 row hrow z hz)) (le_max_left _ _)
      · exact ih
  obtain ⟨hXlen, hMlen, hMrow, hXcap, hMcap⟩ := hInv done
  set st := done.foldl (fun st _ => ellipsoidStepIntAux dIdx D S Mcap V st) (initEllipsoidIntAux dIdx r0SqS)
  set N := (bitEncode ((((dIdx, (D, S)), (Mcap, r0SqS)), V), done ++ rem)).length
  have hCtxLe : (bitEncode (((dIdx, (D, S)), (Mcap, r0SqS)), V)).length ≤ N := by
    simp only [N, FPBridge.bitEncode_pair_len]; omega
  have hL : dIdx.length ≤ N := by
    have h1 := list_length_le_bitEncode_length dIdx
    have h2 : (bitEncode dIdx).length ≤ (bitEncode (((dIdx, (D, S)), (Mcap, r0SqS)), V)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    omega
  have hMcapLen : (encodeNat Mcap).length ≤ N := by
    have h1 : (bitEncode Mcap).length ≤ (bitEncode (((dIdx, (D, S)), (Mcap, r0SqS)), V)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    exact le_trans h1 hCtxLe
  have hR0Len : (encodeNat r0SqS.natAbs).length ≤ N := by
    have h1 : (bitEncode r0SqS).length ≤ (bitEncode (((dIdx, (D, S)), (Mcap, r0SqS)), V)).length := by
      simp only [FPBridge.bitEncode_pair_len]; omega
    have h2 : (encodeNat r0SqS.natAbs).length ≤ (bitEncode r0SqS).length := by
      change (encodeNat r0SqS.natAbs).length ≤ (bitEncode (r0SqS.toNat, (-r0SqS).toNat)).length
      rw [FPBridge.bitEncode_pair_len]
      by_cases h0 : 0 ≤ r0SqS
      · have : r0SqS.natAbs = r0SqS.toNat := by omega
        rw [this]; change (encodeNat r0SqS.toNat).length ≤ 2 * (encodeNat r0SqS.toNat).length + 1 + _; omega
      · have : r0SqS.natAbs = (-r0SqS).toNat := by omega
        rw [this]; change (encodeNat (-r0SqS).toNat).length ≤ 2 * _ + 1 + (encodeNat (-r0SqS).toNat).length; omega
    exact le_trans h2 (le_trans h1 hCtxLe)
  have hBlen : (encodeNat B).length ≤ N := by
    dsimp only [B]
    rcases le_total Mcap r0SqS.natAbs with h | h
    · rw [max_eq_right h]; exact hR0Len
    · rw [max_eq_left h]; exact hMcapLen
  have hZbit : ∀ z : ℤ, z.natAbs ≤ B → (bitEncode z).length ≤ 3 * N + 1 := fun z hz =>
    bitEncode_int_len_le z N (le_trans (encodeNat_length_mono hz) hBlen)
  have hXbit : (bitEncode st.1).length ≤ N * (6 * N + 3) := by
    have h1 := bitEncode_list_bound st.1 (3 * N + 1) (fun z hz => hZbit z (hXcap z hz))
    calc (bitEncode st.1).length ≤ st.1.length * (2 * (3 * N + 1) + 1) := h1
      _ ≤ N * (6 * N + 3) := Nat.mul_le_mul (le_trans hXlen hL) (by omega)
  have hMbit : (bitEncode st.2).length ≤ N * (2 * (N * (6 * N + 3)) + 1) := by
    have hrowBit : ∀ row ∈ st.2, (bitEncode row).length ≤ N * (6 * N + 3) := by
      intro row hrow
      have h1 := bitEncode_list_bound row (3 * N + 1) (fun z hz => hZbit z (hMcap row hrow z hz))
      rw [hMrow row hrow] at h1
      calc (bitEncode row).length ≤ dIdx.length * (2 * (3 * N + 1) + 1) := h1
        _ ≤ N * (6 * N + 3) := Nat.mul_le_mul hL (by omega)
    have h2 := bitEncode_list_bound st.2 (N * (6 * N + 3)) hrowBit
    rw [hMlen] at h2
    exact le_trans h2 (Nat.mul_le_mul_right _ hL)
  have hStBit : (bitEncode st).length = 2 * (bitEncode st.1).length + 1 + (bitEncode st.2).length := by
    rcases st with ⟨a, b⟩; exact FPBridge.bitEncode_pair_len a b
  have hEv : Pbound.eval N = 100 * (N + 2) ^ 3 := by simp [Pbound]
  change (bitEncode st).length ≤ Pbound.eval N
  rw [hStBit, hEv]
  have hCube : (N + 2) ^ 3 = N * N * N + 6 * N * N + 12 * N + 8 := by ring
  rw [hCube]
  nlinarith

/-! ### 3D. Definitions and `FP` Proofs for `G_H2` and `F_H2` -/

def G_H2 (w : List Bool) : List Bool :=
  let p1 := unframe w
  let uList := p1.1
  let xList := (unframe p1.2).1
  let tag0 := uList[0]?.getD false
  let tag1 := uList[1]?.getD false
  if !tag0 then
    if tag1 then [true]
    else
      let x0 := sliceList uList 2 (List.range xList.length)
      [!(decide (xList = x0))]
  else
    let phi := phiVecList xList
    let dummy := phi.map (fun _ => true)
    let coeffs := decIntVec dummy uList.tail
    [decide (0 < dotInt coeffs phi)]

lemma isPolyTime_G_H2 : IsPolyTime G_H2 := by
  have hU : IsPolyTime (fun w : List Bool => (unframe w).1) := isPolyTime_comp isPolyTime_unframe isPolyTime_fst
  have hX : IsPolyTime (fun w : List Bool => (unframe (unframe w).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unframe isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hTag0 : IsPolyTime (fun w : List Bool => (unframe w).1[0]?.getD false) :=
    combineP hU (isPolyTime_const 0) (isPolyTime_listGetD false)
  have hTag1 : IsPolyTime (fun w : List Bool => (unframe w).1[1]?.getD false) :=
    combineP hU (isPolyTime_const 1) (isPolyTime_listGetD false)
  have hX0 : IsPolyTime (fun w : List Bool => sliceList (unframe w).1 2 (List.range (unframe (unframe w).2).1.length)) :=
    combineP (isPolyTime_pair hU (isPolyTime_const 2)) (isPolyTime_comp hX isPolyTime_listIndices) isPolyTime_sliceList
  have hPhi : IsPolyTime (fun w : List Bool => phiVecList (unframe (unframe w).2).1) :=
    isPolyTime_comp hX isPolyTime_phiVecList
  have hDummy : IsPolyTime (fun w : List Bool => (phiVecList (unframe (unframe w).2).1).map (fun _ => true)) :=
    isPolyTime_comp hPhi (isPolyTime_map (isPolyTime_const true))
  have hCoeffs : IsPolyTime (fun w : List Bool =>
      decIntVec ((phiVecList (unframe (unframe w).2).1).map (fun _ => true)) (unframe w).1.tail) :=
    combineP (op := fun p : List Bool × List Bool => decIntVec p.1 p.2)
      hDummy (isPolyTime_comp hU isPolyTime_tail) isPolyTime_decIntVec
  exact isPolyTime_ite (isPolyTime_comp hTag0 isPolyTime_not)
    (isPolyTime_ite hTag1 (isPolyTime_const [true])
      (isPolyTime_comp (isPolyTime_comp (combineP hX hX0 isPolyTime_eqListBool) isPolyTime_not) isPolyTime_singleton))
    (isPolyTime_comp
      (combineP (isPolyTime_const (0 : ℤ)) (combineP hCoeffs hPhi isPolyTime_dotInt) isPolyTime_ltInt)
      isPolyTime_singleton)

theorem fp_G_H2 : FP G_H2 := FP_of_isPolyTime isPolyTime_G_H2

def fuel4Fn (w : List Bool) : List Bool :=
  polyFuel 7 1 (polyFuel 6 1 (polyFuel 6 1 (polyFuel 6 4 w)))

def fuel8Fn (w : List Bool) : List Bool :=
  polyFuel 8 1 (polyFuel 8 4 (polyFuel 1 2 w))

lemma polyFuel_length_eq (B k : ℕ) (w : List Bool) :
    (polyFuel B k w).length = B * (w.length + 1) ^ k := by
  unfold polyFuel
  rw [flatMap_constLen_length _ _ ((w.length + 1) ^ k) (fun _ _ => by simp [powList_length]),
    List.length_replicate]

lemma fuel4Fn_length_ge (w : List Bool) : 1300 * (w.length + 1) ^ 4 ≤ (fuel4Fn w).length := by
  unfold fuel4Fn
  rw [polyFuel_length_eq, polyFuel_length_eq, polyFuel_length_eq, polyFuel_length_eq]
  simp only [pow_one]
  omega

lemma fuel8Fn_length_ge (w : List Bool) : 60 * (w.length + 1) ^ 8 ≤ (fuel8Fn w).length := by
  unfold fuel8Fn
  rw [polyFuel_length_eq, polyFuel_length_eq, polyFuel_length_eq]
  simp only [pow_one]
  have h1 : (w.length + 1) ^ 8 ≤ ((w.length + 1) ^ 2 + 1) ^ 4 := by
    calc (w.length + 1) ^ 8 = ((w.length + 1) ^ 2) ^ 4 := by ring
      _ ≤ ((w.length + 1) ^ 2 + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
  nlinarith

lemma isPolyTime_fuel4Fn : IsPolyTime fuel4Fn := by
  unfold fuel4Fn
  exact isPolyTime_comp
    (isPolyTime_comp
      (isPolyTime_comp (isPolyTime_polyFuel 6 4) (isPolyTime_polyFuel 6 1))
      (isPolyTime_polyFuel 6 1))
    (isPolyTime_polyFuel 7 1)

lemma isPolyTime_fuel8Fn : IsPolyTime fuel8Fn := by
  unfold fuel8Fn
  exact isPolyTime_comp
    (isPolyTime_comp (isPolyTime_polyFuel 1 2) (isPolyTime_polyFuel 8 4))
    (isPolyTime_polyFuel 8 1)

abbrev ParsedF :=
  (((List (List Bool × Bool) × List (List ℤ)) × (List ℕ × List ℕ)) ×
   ((List ℕ × (ℕ × ℕ)) × (ℕ × ℤ))) ×
  ((ℕ × ℕ) × (List ℕ × List Bool))

def parseFPart1 (w : List Bool) : (List (List Bool × Bool) × List (List ℤ)) × (List ℕ × List ℕ) :=
  let p1 := unframe w
  let trainNB := p1.1
  let maskList := (unframe p1.2).1
  let p3 := unframe trainNB
  let paramsNB := p3.1
  let flatEx := (unframe p3.2).1
  let unaryN := (unframe paramsNB).1
  let n := unaryN.length
  let m := maskList.length
  let nIdx := filterRange w n
  let mIdx := List.range m
  let examples := mIdx.map (fun i =>
    (sliceList flatEx (i * (n + 1)) nIdx, flatEx[i * (n + 1) + n]?.getD false))
  let phiEx := examples.map (fun ex => phiVecList ex.1)
  let negIdx := mIdx.flatMap (fun i =>
    if !(examples[i]?.getD ([], false)).2 && maskList[i]?.getD false then [i] else [])
  let posIdx := mIdx.flatMap (fun i =>
    if (examples[i]?.getD ([], false)).2 then [i] else [])
  ((examples, phiEx), (negIdx, posIdx))

def parseFEllCore (p : ((ℕ × List Bool) × List Bool) × (List Bool × List Bool)) :
    ((List ℕ × (ℕ × ℕ)) × (ℕ × ℤ)) × ((ℕ × ℕ) × (List ℕ × List Bool)) :=
  let n := p.1.1.1
  let maskList := p.1.1.2
  let w := p.1.2
  let fuel4 := p.2.1
  let fuel8 := p.2.2
  let m := maskList.length
  let r := findRoot9 w m
  let r3 := r * r * r
  let r6 := r3 * r3
  let mIdx := List.range m
  let D := featDim n
  let dIdx := filterRange fuel4 D
  let S := 2 ^ (filterRange fuel4 (ellScaleExp D)).length
  let Mcap := 2 ^ (filterRange fuel4 (ellCapExp D)).length
  let r0SqS : ℤ := ((2 ^ (filterRange fuel4 (6 * D * D)).length * S : ℕ) : ℤ)
  let stepsFuel := (filterRange fuel8 (ellIters D)).map (fun _ => true)
  (((dIdx, (D, S)), (Mcap, r0SqS)), ((r3, r6), (mIdx, stepsFuel)))

def parseFPart2 (w : List Bool) :
    ((List ℕ × (ℕ × ℕ)) × (ℕ × ℤ)) × ((ℕ × ℕ) × (List ℕ × List Bool)) :=
  let p1 := unframe w
  let trainNB := p1.1
  let maskList := (unframe p1.2).1
  let paramsNB := (unframe trainNB).1
  let n := (unframe paramsNB).1.length
  parseFEllCore (((n, maskList), w), (fuel4Fn w, fuel8Fn w))

def parseF (w : List Bool) : ParsedF :=
  let a := parseFPart1 w
  let b := parseFPart2 w
  ((a, b.1), b.2)

def runParsedF (pf : ParsedF) : List Bool :=
  let examples := pf.1.1.1.1
  let phiEx := pf.1.1.1.2
  let negIdx := pf.1.1.2.1
  let posIdx := pf.1.1.2.2
  let dIdx := pf.1.2.1.1
  let D := pf.1.2.1.2.1
  let S := pf.1.2.1.2.2
  let Mcap := pf.1.2.2.1
  let r0SqS := pf.1.2.2.2
  let r3 := pf.2.1.1
  let r6 := pf.2.1.2
  let mIdx := pf.2.2.1
  let stepsFuel := pf.2.2.2
  let nCard := negIdx.length
  if decide (nCard < r6) then
    if negIdx.isEmpty then [false, true]
    else [false, false] ++ (examples[negIdx.headD 0]?.getD ([], false)).1
  else
    let cands := mIdx.flatMap (fun l =>
      mIdx.flatMap (fun h =>
        if decide (l ≤ h) then
          let negI := negIdx.flatMap (fun i =>
            if decide (l ≤ i) && decide (i ≤ h) then [i] else [])
          if decide (r3 ≤ negI.length) then
            let Vpos := posIdx.map (fun i => phiEx[i]?.getD [])
            let Vneg := negI.map (fun i => (phiEx[i]?.getD []).map (fun z => -z))
            let X := (ellipsoidRunIntAux dIdx D S Mcap r0SqS (Vpos ++ Vneg) stepsFuel).1
            let okLen := decide (X.length = D)
            let okCap := listAll (X.map (fun z => decide (z.natAbs ≤ Mcap)))
            let okPos := listAll (posIdx.map (fun i => decide (0 < dotInt X (phiEx[i]?.getD []))))
            let keepCard := countBool (negIdx.map (fun i => decide (0 < dotInt X (phiEx[i]?.getD []))))
            let okNeg := decide (keepCard + r3 ≤ nCard)
            if okLen && okCap && okPos && okNeg then [X] else []
          else []
        else []))
    [true] ++ encIntVec (cands.headD [])

def F_H2 (w : List Bool) : List Bool := runParsedF (parseF w)

private lemma isPolyTime_parseFPart1 : IsPolyTime parseFPart1 := by
  unfold parseFPart1
  have hTrain : IsPolyTime (fun w : List Bool => (unframe w).1) := isPolyTime_comp isPolyTime_unframe isPolyTime_fst
  have hMask : IsPolyTime (fun w : List Bool => (unframe (unframe w).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unframe isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hParams : IsPolyTime (fun w : List Bool => (unframe (unframe w).1).1) :=
    isPolyTime_comp (isPolyTime_comp hTrain isPolyTime_unframe) isPolyTime_fst
  have hFlat : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hTrain isPolyTime_unframe) isPolyTime_snd) isPolyTime_unframe)
      isPolyTime_fst
  have hN : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).1).1.length) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hParams isPolyTime_unframe) isPolyTime_fst) isPolyTime_listLength
  have hNIdx : IsPolyTime (fun w : List Bool => filterRange w (unframe (unframe (unframe w).1).1).1.length) :=
    combineP isPolyTime_id hN isPolyTime_filterRange
  have hMIdx : IsPolyTime (fun w : List Bool => List.range (unframe (unframe w).2).1.length) :=
    isPolyTime_comp (g := fun xs : List Bool => List.range xs.length) hMask isPolyTime_listIndices
  have hEx : IsPolyTime (fun w : List Bool =>
      (List.range (unframe (unframe w).2).1.length).map (fun i =>
        (sliceList (unframe (unframe (unframe w).1).2).1
          (i * ((unframe (unframe (unframe w).1).1).1.length + 1))
          (filterRange w (unframe (unframe (unframe w).1).1).1.length),
         (unframe (unframe (unframe w).1).2).1[i * ((unframe (unframe (unframe w).1).1).1.length + 1) +
           (unframe (unframe (unframe w).1).1).1.length]?.getD false))) := by
    have hStart : IsPolyTime (fun q : List Bool × ℕ =>
        q.2 * ((unframe (unframe (unframe q.1).1).1).1.length + 1)) :=
      combineP isPolyTime_snd (combineP (isPolyTime_comp isPolyTime_fst hN) (isPolyTime_const 1) isPolyTime_addNat)
        isPolyTime_mulNat
    have hBody := isPolyTime_pair
      (combineP (isPolyTime_pair (isPolyTime_comp isPolyTime_fst hFlat) hStart)
        (isPolyTime_comp isPolyTime_fst hNIdx) isPolyTime_sliceList)
      (combineP (isPolyTime_comp isPolyTime_fst hFlat)
        (combineP hStart (isPolyTime_comp isPolyTime_fst hN) isPolyTime_addNat)
        (isPolyTime_listGetD false))
    exact isPolyTime_mapCtx hMIdx hBody
  have hStage : IsPolyTime (fun p : (List (List Bool × Bool) × List Bool) × List ℕ =>
      ((p.1.1, p.1.1.map (fun ex => phiVecList ex.1)),
       (p.2.flatMap (fun i => if !(p.1.1[i]?.getD ([], false)).2 && p.1.2[i]?.getD false then [i] else []),
        p.2.flatMap (fun i => if (p.1.1[i]?.getD ([], false)).2 then [i] else [])))) := by
    let α := (List (List Bool × Bool) × List Bool) × List ℕ
    have hE : IsPolyTime (fun p : α => p.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hMk : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hMI : IsPolyTime (fun p : α => p.2) := isPolyTime_snd
    have hPhi := isPolyTime_comp hE (isPolyTime_map (isPolyTime_comp isPolyTime_fst isPolyTime_phiVecList))
    have hNeg := isPolyTime_flatMapCtx (γ := ℕ) hMI
      (isPolyTime_ite
        (combineP
          (isPolyTime_comp
            (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hE) isPolyTime_snd (isPolyTime_listGetD ([], false)))
              isPolyTime_snd)
            isPolyTime_not)
          (combineP (isPolyTime_comp isPolyTime_fst hMk) isPolyTime_snd (isPolyTime_listGetD false))
          isPolyTime_and)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const []))
    have hPos := isPolyTime_flatMapCtx (γ := ℕ) hMI
      (isPolyTime_ite
        (isPolyTime_comp (combineP (isPolyTime_comp isPolyTime_fst hE) isPolyTime_snd (isPolyTime_listGetD ([], false)))
          isPolyTime_snd)
        (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
        (isPolyTime_const []))
    exact isPolyTime_pair (isPolyTime_pair hE hPhi) (isPolyTime_pair hNeg hPos)
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hEx hMask) hMIdx) hStage

private lemma isPolyTime_parseFEllCore : IsPolyTime parseFEllCore := by
  unfold parseFEllCore
  let α := ((ℕ × List Bool) × List Bool) × (List Bool × List Bool)
  have hN : IsPolyTime (fun p : α => p.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst
  have hMask : IsPolyTime (fun p : α => p.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd
  have hW : IsPolyTime (fun p : α => p.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hFuel4 : IsPolyTime (fun p : α => p.2.1) := isPolyTime_comp isPolyTime_snd isPolyTime_fst
  have hFuel8 : IsPolyTime (fun p : α => p.2.2) := isPolyTime_comp isPolyTime_snd isPolyTime_snd
  have hM : IsPolyTime (fun p : α => p.1.1.2.length) := isPolyTime_comp hMask isPolyTime_listLength
  have hR : IsPolyTime (fun p : α => findRoot9 p.1.2 p.1.1.2.length) := combineP hW hM isPolyTime_findRoot9
  have hR3 : IsPolyTime (fun p : α => let r := findRoot9 p.1.2 p.1.1.2.length; r * r * r) :=
    combineP (combineP hR hR isPolyTime_mulNat) hR isPolyTime_mulNat
  have hR6 : IsPolyTime (fun p : α => let r := findRoot9 p.1.2 p.1.1.2.length; let r3 := r * r * r; r3 * r3) :=
    combineP hR3 hR3 isPolyTime_mulNat
  have hMIdx : IsPolyTime (fun p : α => List.range p.1.1.2.length) :=
    isPolyTime_comp (g := fun xs : List Bool => List.range xs.length) hMask isPolyTime_listIndices
  have hD : IsPolyTime (fun p : α => featDim p.1.1.1) :=
    combineP (combineP (isPolyTime_const 1) hN isPolyTime_addNat) (combineP hN hN isPolyTime_mulNat) isPolyTime_addNat
  have hD2 : IsPolyTime (fun p : α => featDim p.1.1.1 * featDim p.1.1.1) := combineP hD hD isPolyTime_mulNat
  have hdIdx : IsPolyTime (fun p : α => filterRange p.2.1 (featDim p.1.1.1)) :=
    combineP hFuel4 hD isPolyTime_filterRange
  have hPow2Filter : ∀ (g : α → ℕ), IsPolyTime g →
      IsPolyTime (fun p : α => 2 ^ (filterRange p.2.1 (g p)).length) := by
    intro g hg
    have h1 : IsPolyTime (fun p : α => (filterRange p.2.1 (g p)).map (fun _ => true)) :=
      isPolyTime_comp (combineP hFuel4 hg isPolyTime_filterRange) (isPolyTime_map (isPolyTime_const true))
    have heq : (fun p : α => 2 ^ (filterRange p.2.1 (g p)).length) =
        (fun p : α => 2 ^ ((filterRange p.2.1 (g p)).map (fun _ => true)).length) := by
      funext p; simp
    rw [heq]
    exact isPolyTime_comp (g := fun us : List Bool => 2 ^ us.length) h1 isPolyTime_pow2Len
  have hS : IsPolyTime (fun p : α => 2 ^ (filterRange p.2.1 (ellScaleExp (featDim p.1.1.1))).length) :=
    hPow2Filter _ (combineP (combineP (isPolyTime_const 1000) hD isPolyTime_mulNat) hD isPolyTime_mulNat)
  have hMcap : IsPolyTime (fun p : α => 2 ^ (filterRange p.2.1 (ellCapExp (featDim p.1.1.1))).length) :=
    hPow2Filter _ (combineP (combineP (isPolyTime_const 1300) hD isPolyTime_mulNat) hD isPolyTime_mulNat)
  have hR0SqS : IsPolyTime (fun p : α =>
      ((2 ^ (filterRange p.2.1 (6 * featDim p.1.1.1 * featDim p.1.1.1)).length *
        2 ^ (filterRange p.2.1 (ellScaleExp (featDim p.1.1.1))).length : ℕ) : ℤ)) :=
    isPolyTime_comp
      (combineP (hPow2Filter _ (combineP (combineP (isPolyTime_const 6) hD isPolyTime_mulNat) hD isPolyTime_mulNat))
        hS isPolyTime_mulNat)
      isPolyTime_intOfNat
  have hEllIters : IsPolyTime (fun p : α => ellIters (featDim p.1.1.1)) := by
    have heq : (fun p : α => ellIters (featDim p.1.1.1)) =
        (fun p : α => let d2 := featDim p.1.1.1 * featDim p.1.1.1; 60 * (d2 * d2)) := by
      funext p; unfold ellIters; ring
    rw [heq]
    exact combineP (isPolyTime_const 60) (combineP hD2 hD2 isPolyTime_mulNat) isPolyTime_mulNat
  have hSteps : IsPolyTime (fun p : α => (filterRange p.2.2 (ellIters (featDim p.1.1.1))).map (fun _ => true)) :=
    isPolyTime_comp (combineP hFuel8 hEllIters isPolyTime_filterRange) (isPolyTime_map (isPolyTime_const true))
  exact isPolyTime_pair
    (isPolyTime_pair (isPolyTime_pair hdIdx (isPolyTime_pair hD hS)) (isPolyTime_pair hMcap hR0SqS))
    (isPolyTime_pair (isPolyTime_pair hR3 hR6) (isPolyTime_pair hMIdx hSteps))

private lemma isPolyTime_parseFPart2 : IsPolyTime parseFPart2 := by
  unfold parseFPart2
  have hTrain : IsPolyTime (fun w : List Bool => (unframe w).1) := isPolyTime_comp isPolyTime_unframe isPolyTime_fst
  have hMask : IsPolyTime (fun w : List Bool => (unframe (unframe w).2).1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_unframe isPolyTime_snd) isPolyTime_unframe) isPolyTime_fst
  have hParams : IsPolyTime (fun w : List Bool => (unframe (unframe w).1).1) :=
    isPolyTime_comp (isPolyTime_comp hTrain isPolyTime_unframe) isPolyTime_fst
  have hN : IsPolyTime (fun w : List Bool => (unframe (unframe (unframe w).1).1).1.length) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hParams isPolyTime_unframe) isPolyTime_fst) isPolyTime_listLength
  exact isPolyTime_comp
    (isPolyTime_pair (isPolyTime_pair (isPolyTime_pair hN hMask) isPolyTime_id)
      (isPolyTime_pair isPolyTime_fuel4Fn isPolyTime_fuel8Fn))
    isPolyTime_parseFEllCore

lemma isPolyTime_parseF : IsPolyTime parseF := by
  unfold parseF
  exact isPolyTime_pair
    (isPolyTime_pair isPolyTime_parseFPart1 (isPolyTime_comp isPolyTime_parseFPart2 isPolyTime_fst))
    (isPolyTime_comp isPolyTime_parseFPart2 isPolyTime_snd)

lemma isPolyTime_runParsedF : IsPolyTime runParsedF := by
  have hEx : IsPolyTime (fun pf : ParsedF => pf.1.1.1.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
  have hPhi : IsPolyTime (fun pf : ParsedF => pf.1.1.1.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
  have hNeg : IsPolyTime (fun pf : ParsedF => pf.1.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hPos : IsPolyTime (fun pf : ParsedF => pf.1.1.2.2) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
  have hEllP : IsPolyTime (fun pf : ParsedF => pf.1.2) :=
    isPolyTime_comp isPolyTime_fst isPolyTime_snd
  have hD : IsPolyTime (fun pf : ParsedF => pf.1.2.1.2.1) :=
    isPolyTime_comp (isPolyTime_comp (isPolyTime_comp hEllP isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
  have hMcap : IsPolyTime (fun pf : ParsedF => pf.1.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp hEllP isPolyTime_snd) isPolyTime_fst
  have hR3 : IsPolyTime (fun pf : ParsedF => pf.2.1.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_fst
  have hR6 : IsPolyTime (fun pf : ParsedF => pf.2.1.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_fst) isPolyTime_snd
  have hMIdx : IsPolyTime (fun pf : ParsedF => pf.2.2.1) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_fst
  have hSteps : IsPolyTime (fun pf : ParsedF => pf.2.2.2) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_snd isPolyTime_snd) isPolyTime_snd
  have hNCard : IsPolyTime (fun pf : ParsedF => pf.1.1.2.1.length) :=
    isPolyTime_comp hNeg isPolyTime_listLength
  have hCase1 : IsPolyTime (fun pf : ParsedF =>
      if pf.1.1.2.1.isEmpty then [false, true]
      else [false, false] ++ (pf.1.1.1.1[pf.1.1.2.1.headD 0]?.getD ([], false)).1) :=
    isPolyTime_ite (isPolyTime_comp hNeg isPolyTime_isEmpty) (isPolyTime_const [false, true])
      (combineP (isPolyTime_const [false, false])
        (isPolyTime_comp (combineP hEx (isPolyTime_comp hNeg (isPolyTime_headD 0)) (isPolyTime_listGetD ([], false)))
          isPolyTime_fst)
        isPolyTime_append)
  have hCands : IsPolyTime (fun pf : ParsedF =>
      pf.2.2.1.flatMap (fun l =>
        pf.2.2.1.flatMap (fun h =>
          if decide (l ≤ h) then
            let negI := pf.1.1.2.1.flatMap (fun i =>
              if decide (l ≤ i) && decide (i ≤ h) then [i] else [])
            if decide (pf.2.1.1 ≤ negI.length) then
              let Vpos := pf.1.1.2.2.map (fun i => pf.1.1.1.2[i]?.getD [])
              let Vneg := negI.map (fun i => (pf.1.1.1.2[i]?.getD []).map (fun z => -z))
              let X := (ellipsoidRunIntAux pf.1.2.1.1 pf.1.2.1.2.1 pf.1.2.1.2.2 pf.1.2.2.1 pf.1.2.2.2
                (Vpos ++ Vneg) pf.2.2.2).1
              let okLen := decide (X.length = pf.1.2.1.2.1)
              let okCap := listAll (X.map (fun z => decide (z.natAbs ≤ pf.1.2.2.1)))
              let okPos := listAll (pf.1.1.2.2.map (fun i => decide (0 < dotInt X (pf.1.1.1.2[i]?.getD []))))
              let keepCard := countBool (pf.1.1.2.1.map (fun i => decide (0 < dotInt X (pf.1.1.1.2[i]?.getD []))))
              let okNeg := decide (keepCard + pf.2.1.1 ≤ pf.1.1.2.1.length)
              if okLen && okCap && okPos && okNeg then [X] else []
            else []
          else []))) := by
    let γ := (ParsedF × ℕ) × ℕ
    have hPf : IsPolyTime (fun q : γ => q.1.1) := isPolyTime_comp isPolyTime_fst isPolyTime_fst
    have hL : IsPolyTime (fun q : γ => q.1.2) := isPolyTime_comp isPolyTime_fst isPolyTime_snd
    have hH : IsPolyTime (fun q : γ => q.2) := isPolyTime_snd
    have hNegI : IsPolyTime (fun q : γ =>
        q.1.1.1.1.2.1.flatMap (fun i => if decide (q.1.2 ≤ i) && decide (i ≤ q.2) then [i] else [])) :=
      isPolyTime_flatMapCtx (isPolyTime_comp hPf hNeg)
        (isPolyTime_ite
          (combineP
            (combineP (isPolyTime_comp isPolyTime_fst hL) isPolyTime_snd isPolyTime_leNat)
            (combineP isPolyTime_snd (isPolyTime_comp isPolyTime_fst hH) isPolyTime_leNat)
            isPolyTime_and)
          (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
          (isPolyTime_const []))
    have hVpos : IsPolyTime (fun q : γ => q.1.1.1.1.2.2.map (fun i => q.1.1.1.1.1.2[i]?.getD [])) :=
      isPolyTime_mapCtx (isPolyTime_comp hPf hPos)
        (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hPf) hPhi) isPolyTime_snd (isPolyTime_listGetD []))
    have hVneg : IsPolyTime (fun q : γ =>
        (q.1.1.1.1.2.1.flatMap (fun i => if decide (q.1.2 ≤ i) && decide (i ≤ q.2) then [i] else [])).map
          (fun i => (q.1.1.1.1.1.2[i]?.getD []).map (fun z => -z))) :=
      isPolyTime_mapCtx hNegI
        (isPolyTime_comp
          (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hPf) hPhi) isPolyTime_snd (isPolyTime_listGetD []))
          (isPolyTime_map isPolyTime_intNeg))
    have hRunX : IsPolyTime (fun q : γ =>
        (ellipsoidRunIntAux q.1.1.1.2.1.1 q.1.1.1.2.1.2.1 q.1.1.1.2.1.2.2 q.1.1.1.2.2.1 q.1.1.1.2.2.2
          (q.1.1.1.1.2.2.map (fun i => q.1.1.1.1.1.2[i]?.getD []) ++
           (q.1.1.1.1.2.1.flatMap (fun i => if decide (q.1.2 ≤ i) && decide (i ≤ q.2) then [i] else [])).map
             (fun i => (q.1.1.1.1.1.2[i]?.getD []).map (fun z => -z)))
          q.1.1.2.2.2).1) :=
      isPolyTime_comp
        (isPolyTime_comp
          (isPolyTime_pair
            (isPolyTime_pair (isPolyTime_comp hPf hEllP) (combineP hVpos hVneg isPolyTime_append))
            (isPolyTime_comp hPf hSteps))
          isPolyTime_ellipsoidRunIntAux)
        isPolyTime_fst
    have hOkLen := combineP (isPolyTime_comp hRunX isPolyTime_listLength) (isPolyTime_comp hPf hD) isPolyTime_eqNat
    have hOkCap := isPolyTime_comp
      (isPolyTime_mapCtx hRunX
        (combineP (isPolyTime_comp isPolyTime_snd isPolyTime_intNatAbs)
          (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hPf) hMcap) isPolyTime_leNat))
      isPolyTime_listAll
    have hOkPos := isPolyTime_comp
      (isPolyTime_mapCtx (isPolyTime_comp hPf hPos)
        (combineP (isPolyTime_const (0 : ℤ))
          (combineP (isPolyTime_comp isPolyTime_fst hRunX)
            (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hPf) hPhi) isPolyTime_snd (isPolyTime_listGetD []))
            isPolyTime_dotInt)
          isPolyTime_ltInt))
      isPolyTime_listAll
    have hKeep := isPolyTime_comp
      (isPolyTime_mapCtx (isPolyTime_comp hPf hNeg)
        (combineP (isPolyTime_const (0 : ℤ))
          (combineP (isPolyTime_comp isPolyTime_fst hRunX)
            (combineP (isPolyTime_comp (isPolyTime_comp isPolyTime_fst hPf) hPhi) isPolyTime_snd (isPolyTime_listGetD []))
            isPolyTime_dotInt)
          isPolyTime_ltInt))
      isPolyTime_countBool
    have hOkNeg := combineP (combineP hKeep (isPolyTime_comp hPf hR3) isPolyTime_addNat)
      (isPolyTime_comp hPf hNCard) isPolyTime_leNat
    have hAllOk := combineP (combineP (combineP hOkLen hOkCap isPolyTime_and) hOkPos isPolyTime_and) hOkNeg isPolyTime_and
    have hBody := isPolyTime_ite (combineP hL hH isPolyTime_leNat)
      (isPolyTime_ite (combineP (isPolyTime_comp hPf hR3) (isPolyTime_comp hNegI isPolyTime_listLength) isPolyTime_leNat)
        (isPolyTime_ite hAllOk (isPolyTime_comp hRunX isPolyTime_singleton) (isPolyTime_const []))
        (isPolyTime_const []))
      (isPolyTime_const [])
    have hInner := isPolyTime_flatMapCtx (isPolyTime_comp (isPolyTime_fst (β := ℕ)) hMIdx) hBody
    exact isPolyTime_flatMapCtx hMIdx hInner
  have hCase2 : IsPolyTime (fun pf : ParsedF =>
      [true] ++ encIntVec ((pf.2.2.1.flatMap (fun l =>
        pf.2.2.1.flatMap (fun h =>
          if decide (l ≤ h) then
            let negI := pf.1.1.2.1.flatMap (fun i =>
              if decide (l ≤ i) && decide (i ≤ h) then [i] else [])
            if decide (pf.2.1.1 ≤ negI.length) then
              let Vpos := pf.1.1.2.2.map (fun i => pf.1.1.1.2[i]?.getD [])
              let Vneg := negI.map (fun i => (pf.1.1.1.2[i]?.getD []).map (fun z => -z))
              let X := (ellipsoidRunIntAux pf.1.2.1.1 pf.1.2.1.2.1 pf.1.2.1.2.2 pf.1.2.2.1 pf.1.2.2.2
                (Vpos ++ Vneg) pf.2.2.2).1
              let okLen := decide (X.length = pf.1.2.1.2.1)
              let okCap := listAll (X.map (fun z => decide (z.natAbs ≤ pf.1.2.2.1)))
              let okPos := listAll (pf.1.1.2.2.map (fun i => decide (0 < dotInt X (pf.1.1.1.2[i]?.getD []))))
              let keepCard := countBool (pf.1.1.2.1.map (fun i => decide (0 < dotInt X (pf.1.1.1.2[i]?.getD []))))
              let okNeg := decide (keepCard + pf.2.1.1 ≤ pf.1.1.2.1.length)
              if okLen && okCap && okPos && okNeg then [X] else []
            else []
          else []))).headD [])) :=
    combineP (isPolyTime_const [true])
      (isPolyTime_comp (isPolyTime_comp hCands (isPolyTime_headD [])) isPolyTime_encIntVec)
      isPolyTime_append
  exact isPolyTime_ite (combineP hNCard hR6 isPolyTime_ltNat) hCase1 hCase2

theorem fp_F_H2 : FP F_H2 :=
  FP_of_isPolyTime (isPolyTime_comp (f := parseF) (g := runParsedF) isPolyTime_parseF isPolyTime_runParsedF)

end OMA.TwoHalfH2.Poly


/-! ## Part 4: Semantic Correctness and Final Proof of `H2` -/

namespace OMA.TwoHalfH2.Main

open OMA.TwoHalfH2.Math OMA.TwoHalfH2.Poly OMA.TwoHalfH2.PolyBridge OMA.TwoHalfH2.FPBridge
open OMA.S_g_learn_two_halfspaces_distribution_free
open OMA.R_g_learn_two_halfspaces_distribution_free_R1
open Finset

lemma list_ofFn_eq_map_range {m : ℕ} {α : Type*} (f : Fin m → α) (d : α) :
    List.ofFn f = (List.range m).map (fun j => if hj : j < m then f ⟨j, hj⟩ else d) := by
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi1
    simp [List.getElem_ofFn, hi1]

lemma trainingRows_eq_flatMap {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (List.ofFn (fun j => (List.ofFn (xs j)) ++ [f (xs j)])).flatten =
      (List.range m).flatMap (fun j =>
        if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []) := by
  rw [list_ofFn_eq_map_range _ [], List.flatten_eq_flatMap, List.flatMap_map]
  rfl

lemma trainingRows_getElem? {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) (i : Fin m) :
    let rows := (List.ofFn (fun j => (List.ofFn (xs j)) ++ [f (xs j)])).flatten
    sliceList rows (i.val * (n + 1)) (List.range n) = List.ofFn (xs i) ∧
    rows[i.val * (n + 1) + n]?.getD false = f (xs i) := by
  intro rows
  have hrowEq : rows = (List.range m).flatMap (fun j =>
      if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []) :=
    trainingRows_eq_flatMap f xs
  have hblkLen : ∀ j < m,
      (if hj : j < m then List.ofFn (xs ⟨j, hj⟩) ++ [f (xs ⟨j, hj⟩)] else []).length = n + 1 := by
    intro j hj; simp [hj, List.length_ofFn]
  constructor
  · apply List.ext_getElem
    · simp [sliceList, List.length_ofFn]
    · intro t ht1 ht2
      simp only [sliceList, List.length_map, List.length_range] at ht1
      simp only [sliceList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [hrowEq, flatMap_range_getElem? m (n + 1) _ hblkLen i.isLt (by omega)]
      rw [dif_pos i.isLt, List.getElem?_append_left (by rw [List.length_ofFn]; exact ht1),
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ht1), List.getElem_ofFn,
        Option.getD_some]
  · rw [hrowEq, flatMap_range_getElem? m (n + 1) _ hblkLen i.isLt (by omega)]
    rw [dif_pos i.isLt, List.getElem?_append_right (by rw [List.length_ofFn]),
      List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma ofFn_getD_eq_append_replicate {r : ℕ} (s : Word) (hs : s.length ≤ r) :
    List.ofFn (fun i : Fin r => s[i.val]?.getD false) = s ++ List.replicate (r - s.length) false := by
  apply List.ext_getElem
  · simp [List.length_ofFn]; omega
  · intro k hk1 hk2
    simp only [List.length_ofFn] at hk1
    simp only [List.length_append, List.length_replicate] at hk2
    rw [List.getElem_ofFn]; dsimp only
    by_cases hks : k < s.length
    · rw [List.getElem?_eq_getElem hks, Option.getD_some, List.getElem_append_left hks]
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.getElem_append_right (by omega),
        List.getElem_replicate]

lemma G_H2_const_true {n r : ℕ} (hr : 2 ≤ r) (x : Cube n) :
    let s : Word := [false, true]
    let u : Cube r := fun i => s[i.val]?.getD false
    (G_H2 (tuple [List.ofFn u, List.ofFn x])).head?.getD false = true := by
  intro s u
  have hu : List.ofFn u = [false, true] ++ List.replicate (r - 2) false := by
    dsimp only [u]; rw [ofFn_getD_eq_append_replicate s (by simp [s]; omega)]; simp [s]
  unfold G_H2
  have htu := unframe_tuple2 (List.ofFn u) (List.ofFn x)
  dsimp only at htu ⊢
  rw [htu.1, htu.2, hu]
  simp

lemma G_H2_excl_point {n r : ℕ} (x0 x : Cube n) (hr : 2 + n ≤ r) :
    let s : Word := [false, false] ++ List.ofFn x0
    let u : Cube r := fun i => s[i.val]?.getD false
    (G_H2 (tuple [List.ofFn u, List.ofFn x])).head?.getD false = decide (x ≠ x0) := by
  intro s u
  have hslen : s.length = 2 + n := by simp [s, List.length_ofFn]; omega
  have hu : List.ofFn u = [false, false] ++ List.ofFn x0 ++ List.replicate (r - s.length) false := by
    dsimp only [u]; rw [ofFn_getD_eq_append_replicate s (by omega)]
  unfold G_H2
  have htu := unframe_tuple2 (List.ofFn u) (List.ofFn x)
  dsimp only at htu ⊢
  rw [htu.1, htu.2, hu]
  have hslice : sliceList ([false, false] ++ List.ofFn x0 ++ List.replicate (r - s.length) false) 2
      (List.range (List.ofFn x).length) = List.ofFn x0 := by
    apply List.ext_getElem
    · simp [sliceList, List.length_ofFn]
    · intro k hk1 hk2
      simp only [sliceList, List.length_map, List.length_range, List.length_ofFn] at hk1
      simp only [sliceList, List.getElem_map, List.getElem_range]
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_cons,
        List.length_singleton, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [List.length_ofFn, hk1]),
        List.getElem?_eq_getElem (by simp [List.length_ofFn, hk1]), Option.getD_some]
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
    Option.getD_some, Bool.not_false, ↓reduceIte, List.getElem?_cons_succ, Bool.false_eq_true,
    List.head?_cons]
  rw [show ([false, false] ++ List.ofFn x0 ++ List.replicate (r - s.length) false) =
      false :: false :: (List.ofFn x0 ++ List.replicate (r - s.length) false) by simp] at hslice
  simp only [hslice]
  have heq : decide (List.ofFn x = List.ofFn x0) = decide (x = x0) := by
    simp only [decide_eq_decide]
    exact ⟨fun h => List.ofFn_injective h, fun h => congrArg List.ofFn h⟩
  rw [heq]
  by_cases h : x = x0 <;> simp [h]

lemma G_H2_linear {n r : ℕ} (X : List ℤ) (hXlen : X.length = featDim n)
    (hSlen : ([true] ++ encIntVec X).length ≤ r) (x : Cube n) :
    let s : Word := [true] ++ encIntVec X
    let u : Cube r := fun i => s[i.val]?.getD false
    (G_H2 (tuple [List.ofFn u, List.ofFn x])).head?.getD false =
      decide (0 < dotInt X (phiVecList (List.ofFn x))) := by
  intro s u
  have hu : List.ofFn u = true :: (encIntVec X ++ List.replicate (r - s.length) false) := by
    dsimp only [u]; rw [ofFn_getD_eq_append_replicate s hSlen]; simp [s]
  unfold G_H2
  have htu := unframe_tuple2 (List.ofFn u) (List.ofFn x)
  dsimp only at htu ⊢
  rw [htu.1, htu.2, hu]
  simp only [List.getElem?_cons_zero, Option.getD_some, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, List.tail_cons, List.head?_cons]
  have hdummy : (phiVecList (List.ofFn x)).map (fun _ => true) = List.replicate X.length true := by
    rw [List.map_const', phiVecList_length, List.length_ofFn, hXlen]
  simp only [hdummy, decIntVec_encIntVec_append]

lemma filter_range_length_eq_card {m : ℕ} (P : Fin m → Bool) :
    ((List.range m).filter (fun i => if hi : i < m then P ⟨i, hi⟩ else false)).length =
      (Finset.univ.filter (fun i : Fin m => P i = true)).card := by
  rw [← countBool_fin_eq_card P, countBool_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

lemma countBool_map_filter_range {m : ℕ} (P Q : Fin m → Bool) :
    countBool (((List.range m).filter (fun i => if hi : i < m then P ⟨i, hi⟩ else false)).map
      (fun i => if hi : i < m then Q ⟨i, hi⟩ else false)) =
      ((Finset.univ.filter (fun i : Fin m => P i = true)).filter (fun i => Q i = true)).card := by
  rw [countBool_eq_countP, List.countP_map, List.countP_eq_length_filter, List.filter_filter]
  simp only [Function.comp_apply, id_eq]
  have hcomm : (fun a : ℕ => ((if hi : a < m then Q ⟨a, hi⟩ else false) &&
      (if hi : a < m then P ⟨a, hi⟩ else false))) =
      (fun i : ℕ => if hi : i < m then (P ⟨i, hi⟩ && Q ⟨i, hi⟩) else false) := by
    funext i; by_cases hi : i < m <;> simp [hi, Bool.and_comm]
  rw [hcomm, filter_range_length_eq_card (fun i => P i && Q i)]
  congr 1; ext i; simp [Bool.and_eq_true]

lemma dotInt_map_neg (X v : List ℤ) :
    dotInt X (v.map (fun z => -z)) = -dotInt X v := by
  unfold dotInt
  induction X generalizing v with
  | nil => simp
  | cons a rest ih =>
    cases v with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih bs]
      ring

theorem prove_H2 : H2 := by
  refine ⟨F_H2, G_H2, 100000, 6, fp_F_H2, fp_G_H2, ?_⟩
  intro n B r hn hr4 hPolyR f xs mask
  dsimp only
  intro hDisj y
  set N := Finset.univ.filter (fun i : Fin (r ^ 9) => f (xs i) = false ∧ mask i = true)
  set w : Word := tuple [trainingInput (tuple [unary n, unary B]) f xs, List.ofFn mask, y]
  set D : ℕ := featDim n
  have hDge3 : 3 ≤ D := by unfold D featDim; nlinarith
  have hDle3n2 : D ≤ 3 * n * n := by unfold D featDim; nlinarith
  -- Basic length bounds on `w`
  have hFrameLen : ∀ a : Word, a.length ≤ (frame a).length := fun a => by
    simp [frame]
  have hMleW : r ^ 9 ≤ w.length := by
    have hw : w = frame (trainingInput (tuple [unary n, unary B]) f xs) ++
        frame (List.ofFn mask) ++ frame y := by simp [w, tuple, List.append_assoc]
    rw [hw, List.length_append, List.length_append]
    have h1 := hFrameLen (List.ofFn mask)
    rw [List.length_ofFn] at h1; omega
  have hRleW : r ≤ w.length := by
    have : r ≤ r ^ 9 := Nat.le_self_pow (by decide : 9 ≠ 0) r
    omega
  have hNleW : n ≤ w.length := by
    have hw : w = frame (trainingInput (tuple [unary n, unary B]) f xs) ++
        frame (List.ofFn mask) ++ frame y := by simp [w, tuple, List.append_assoc]
    have ht : trainingInput (tuple [unary n, unary B]) f xs =
        frame (tuple [unary n, unary B]) ++ frame ((List.ofFn (fun i => List.ofFn (xs i) ++ [f (xs i)])).flatten) := by
      simp [trainingInput, tuple]
    have hp : tuple [unary n, unary B] = frame (unary n) ++ frame (unary B) := by simp [tuple]
    have h1 : n = (unary n).length := by simp [unary]
    have h2 := hFrameLen (unary n)
    have h3 := hFrameLen (tuple [unary n, unary B])
    have h4 := hFrameLen (trainingInput (tuple [unary n, unary B]) f xs)
    rw [hw, ht, hp] at *; simp only [List.length_append] at *; omega
  -- Fuel bounds on `w`
  have hDleW2 : D ≤ (w.length + 1) ^ 2 := by
    unfold D featDim; nlinarith
  have hFuel4Len : 1300 * (w.length + 1) ^ 4 ≤ (fuel4Fn w).length := fuel4Fn_length_ge w
  have hFuel8Len : 60 * (w.length + 1) ^ 8 ≤ (fuel8Fn w).length := fuel8Fn_length_ge w
  have hDleF4 : D ≤ (fuel4Fn w).length := by
    have h1 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hScaleLeF4 : ellScaleExp D ≤ (fuel4Fn w).length := by
    unfold ellScaleExp
    have h1 : D * D ≤ (w.length + 1) ^ 4 := by
      calc D * D ≤ (w.length + 1) ^ 2 * (w.length + 1) ^ 2 := Nat.mul_le_mul hDleW2 hDleW2
        _ = (w.length + 1) ^ 4 := by ring
    nlinarith
  have hCapLeF4 : ellCapExp D ≤ (fuel4Fn w).length := by
    unfold ellCapExp
    have h1 : D * D ≤ (w.length + 1) ^ 4 := by
      calc D * D ≤ (w.length + 1) ^ 2 * (w.length + 1) ^ 2 := Nat.mul_le_mul hDleW2 hDleW2
        _ = (w.length + 1) ^ 4 := by ring
    nlinarith
  have h6D2LeF4 : 6 * D * D ≤ (fuel4Fn w).length := by
    have h1 : D * D ≤ (w.length + 1) ^ 4 := by
      calc D * D ≤ (w.length + 1) ^ 2 * (w.length + 1) ^ 2 := Nat.mul_le_mul hDleW2 hDleW2
        _ = (w.length + 1) ^ 4 := by ring
    nlinarith
  have hItersLeF8 : ellIters D ≤ (fuel8Fn w).length := by
    unfold ellIters
    have h1 : D ^ 4 ≤ (w.length + 1) ^ 8 := by
      calc D ^ 4 ≤ ((w.length + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left hDleW2 4
        _ = (w.length + 1) ^ 8 := by ring
    omega
  -- Exact unpacking of `parseF w`
  have hUnf1 := unframe_tuple3 (trainingInput (tuple [unary n, unary B]) f xs) (List.ofFn mask) y
  have hUnf2 := unframe_tuple2 (tuple [unary n, unary B])
    ((List.ofFn (fun i => List.ofFn (xs i) ++ [f (xs i)])).flatten)
  have hUnf3 := unframe_tuple2 (unary n) (unary B)
  let examples0 : List (List Bool × Bool) := (List.range (r ^ 9)).map (fun i =>
    if hi : i < r ^ 9 then (List.ofFn (xs ⟨i, hi⟩), f (xs ⟨i, hi⟩)) else ([], false))
  let phiEx0 : List (List ℤ) := examples0.map (fun ex => phiVecList ex.1)
  let negIdx0 : List ℕ := (List.range (r ^ 9)).filter (fun i =>
    if hi : i < r ^ 9 then !(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩ else false)
  let posIdx0 : List ℕ := (List.range (r ^ 9)).filter (fun i =>
    if hi : i < r ^ 9 then f (xs ⟨i, hi⟩) else false)
  let S : ℕ := 2 ^ ellScaleExp D
  let Mcap : ℕ := 2 ^ ellCapExp D
  let r0SqS : ℤ := ((2 ^ (6 * D * D) * S : ℕ) : ℤ)
  have hParseEq : parseF w =
      ((((examples0, phiEx0), (negIdx0, posIdx0)), ((List.range D, (D, S)), (Mcap, r0SqS))),
       ((r * r * r, (r * r * r) * (r * r * r)), (List.range (r ^ 9), List.replicate (ellIters D) true))) := by
    unfold parseF parseFPart1 parseFPart2 parseFEllCore
    dsimp only at hUnf1 hUnf2 hUnf3 ⊢
    rw [hUnf1.1, hUnf1.2]
    unfold trainingInput
    rw [hUnf2.1, hUnf2.2, hUnf3.1]
    have hDdef : featDim n = D := rfl
    simp only [unary, List.length_replicate, List.length_ofFn, hDdef, findRoot9_pow9 w r hRleW,
      filterRange_eq_range w n hNleW, filterRange_eq_range _ D hDleF4,
      filterRange_eq_range _ (ellScaleExp D) hScaleLeF4,
      filterRange_eq_range _ (ellCapExp D) hCapLeF4,
      filterRange_eq_range _ (6 * D * D) h6D2LeF4,
      filterRange_eq_range _ (ellIters D) hItersLeF8,
      List.length_range, List.map_const']
    have hExEq : (List.range (r ^ 9)).map (fun i =>
        (sliceList ((List.ofFn (fun j => List.ofFn (xs j) ++ [f (xs j)])).flatten) (i * (n + 1)) (List.range n),
         ((List.ofFn (fun j => List.ofFn (xs j) ++ [f (xs j)])).flatten)[i * (n + 1) + n]?.getD false)) = examples0 := by
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      have htr := trainingRows_getElem? f xs ⟨i, hi⟩
      dsimp only at htr
      rw [htr.1, htr.2]; simp [hi]
    rw [hExEq]
    have hNegEq : (List.range (r ^ 9)).flatMap (fun i =>
        if !(examples0[i]?.getD ([], false)).2 && (List.ofFn mask)[i]?.getD false then [i] else []) = negIdx0 := by
      rw [← filter_eq_flatMap_ite]
      apply List.filter_congr
      intro i hi; rw [List.mem_range] at hi
      simp [examples0, hi]
    have hPosEq : (List.range (r ^ 9)).flatMap (fun i =>
        if (examples0[i]?.getD ([], false)).2 then [i] else []) = posIdx0 := by
      rw [← filter_eq_flatMap_ite]
      apply List.filter_congr
      intro i hi; rw [List.mem_range] at hi
      simp [examples0, hi]
    rw [hNegEq, hPosEq]
  -- Basic facts about `negIdx0`, `posIdx0`, `phiEx0`
  have hNegCard : negIdx0.length = N.card := by
    rw [filter_range_length_eq_card (fun i : Fin (r ^ 9) => !(f (xs i)) && mask i)]
    congr 1; ext i; simp [N, Bool.and_eq_true]
  have hPhiGet : ∀ i : Fin (r ^ 9), phiEx0[i.val]?.getD [] = phiVecList (List.ofFn (xs i)) := by
    intro i; simp [phiEx0, examples0, i.isLt]
  have hr3 : r * r * r = r ^ 3 := by ring
  have hr6 : r ^ 3 * r ^ 3 = r ^ 6 := by ring
  have hSize2n : 2 + n ≤ r := by
    have h1 : 2 + n ≤ polyBound 100000 6 (n + B) := by
      unfold polyBound
      have hge1 : 1 ≤ (n + B + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      have hpow : n + B + 1 ≤ (n + B + 1) ^ 6 := Nat.le_self_pow (by decide : 6 ≠ 0) _
      omega
    omega
  -- Now split on `N.card < r^6` vs `r^6 ≤ N.card`
  change let s := F_H2 w; _
  dsimp only
  unfold F_H2
  rw [hParseEq]
  unfold runParsedF
  dsimp only
  simp only [hNegCard, hr6, hr3]
  by_cases hSmall : N.card < r ^ 6
  · rw [if_pos (by simp [hSmall])]
    by_cases hEmpty : negIdx0.isEmpty = true
    · rw [if_pos hEmpty]
      have hN0 : N.card = 0 := by rw [← hNegCard]; rw [List.isEmpty_iff_length_eq_zero] at hEmpty; exact hEmpty
      refine ⟨fun i _ => G_H2_const_true (by omega) (xs i),
        fun hne => absurd (Finset.card_pos.mpr hne) (by omega),
        fun hge => absurd hge (by omega)⟩
    · rw [if_neg hEmpty]
      have hNeNil : negIdx0 ≠ [] := by intro h; rw [h] at hEmpty; simp at hEmpty
      obtain ⟨i0, rest, hi0Eq⟩ := List.exists_cons_of_ne_nil hNeNil
      have hi0Mem : i0 ∈ negIdx0 := hi0Eq ▸ List.mem_cons_self ..
      rw [List.mem_filter, List.mem_range] at hi0Mem
      obtain ⟨hi0Lt, hi0Cond⟩ := hi0Mem
      rw [dif_pos hi0Lt, Bool.and_eq_true, Bool.not_eq_true'] at hi0Cond
      let idx0 : Fin (r ^ 9) := ⟨i0, hi0Lt⟩
      have hIdx0N : idx0 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0Cond.1, hi0Cond.2⟩
      have hHeadEq : (examples0[negIdx0.headD 0]?.getD ([], false)).1 = List.ofFn (xs idx0) := by
        rw [hi0Eq, List.headD_cons]; simp [examples0, hi0Lt, idx0]
      rw [hHeadEq]
      have hgEq : ∀ x : Cube n,
          (G_H2 (tuple [List.ofFn (fun i : Fin r => ([false, false] ++ List.ofFn (xs idx0))[i.val]?.getD false),
            List.ofFn x])).head?.getD false = decide (x ≠ xs idx0) := fun x => G_H2_excl_point (xs idx0) x hSize2n
      refine ⟨fun i hfi => ?_, fun _ => ?_, fun hge => absurd hge (by omega)⟩
      · rw [hgEq (xs i), decide_eq_true_eq]
        intro heq; rw [heq, hi0Cond.1] at hfi; simp at hfi
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
        have hmem : idx0 ∈ N.filter (fun i =>
            (G_H2 (tuple [List.ofFn (fun j : Fin r => ([false, false] ++ List.ofFn (xs idx0))[j.val]?.getD false),
              List.ofFn (xs i)])).head?.getD false = true) := hEq.symm ▸ hIdx0N
        rw [Finset.mem_filter, hgEq (xs idx0)] at hmem
        simp at hmem
  · -- Case 2: `r^6 ≤ N.card`
    rw [if_neg (by simp [hSmall])]
    have hGe6 : r ^ 6 ≤ N.card := by omega
    have hSepEx : ∃ l h : Fin (r ^ 9),
        let I := N.filter (fun i => l ≤ i ∧ i ≤ h)
        r ^ 3 ≤ I.card ∧ ∃ L : List (((Fin n → ℤ) × ℤ) × ((Fin n → ℤ) × ℤ)),
          (∀ i, f (xs i) = true → 0 < (L.map fun q =>
            (2 * ((∑ j, if xs i j then q.1.1 j else 0) - q.1.2) + 1) *
            (2 * ((∑ j, if xs i j then q.2.1 j else 0) - q.2.2) + 1)).sum) ∧
          (∀ i ∈ I, (L.map fun q =>
            (2 * ((∑ j, if xs i j then q.1.1 j else 0) - q.1.2) + 1) *
            (2 * ((∑ j, if xs i j then q.2.1 j else 0) - q.2.2) + 1)).sum < 0) := by
      rcases hDisj with hlt | hEx
      · omega
      · exact hEx
    set cands := (List.range (r ^ 9)).flatMap (fun l =>
      (List.range (r ^ 9)).flatMap (fun h =>
        if decide (l ≤ h) then
          let negI := negIdx0.flatMap (fun i => if decide (l ≤ i) && decide (i ≤ h) then [i] else [])
          if decide (r ^ 3 ≤ negI.length) then
            let Vpos := posIdx0.map (fun i => phiEx0[i]?.getD [])
            let Vneg := negI.map (fun i => (phiEx0[i]?.getD []).map (fun z => -z))
            let X := (ellipsoidRunIntAux (List.range D) D S Mcap r0SqS (Vpos ++ Vneg) (List.replicate (ellIters D) true)).1
            let okLen := decide (X.length = D)
            let okCap := listAll (X.map (fun z => decide (z.natAbs ≤ Mcap)))
            let okPos := listAll (posIdx0.map (fun i => decide (0 < dotInt X (phiEx0[i]?.getD []))))
            let keepCard := countBool (negIdx0.map (fun i => decide (0 < dotInt X (phiEx0[i]?.getD []))))
            let okNeg := decide (keepCard + r ^ 3 ≤ N.card)
            if okLen && okCap && okPos && okNeg then [X] else []
          else []
        else []))
    -- Prove `cands ≠ []` using the witness `(l, h, L)` and `ellipsoid_finds_separator`
    have hCandsNe : cands ≠ [] := by
      obtain ⟨l, h, hIcard, L, hLpos, hLneg⟩ := hSepEx
      set I := N.filter (fun i => l ≤ i ∧ i ≤ h)
      have hIne : I.Nonempty := Finset.card_pos.mp (by
        have : 0 < r ^ 3 := by positivity
        omega)
      obtain ⟨iMid, hiMid⟩ := hIne
      have hlh : l.val ≤ h.val := by
        have := (Finset.mem_filter.mp hiMid).2
        exact le_trans this.1 this.2
      let negI := negIdx0.flatMap (fun i => if decide (l.val ≤ i) && decide (i ≤ h.val) then [i] else [])
      have hNegIEq : negI = (List.range (r ^ 9)).filter (fun i =>
          if hi : i < r ^ 9 then (!(f (xs ⟨i, hi⟩)) && mask ⟨i, hi⟩) && (decide (l.val ≤ i) && decide (i ≤ h.val)) else false) := by
        dsimp only [negI, negIdx0]
        rw [← filter_eq_flatMap_ite, List.filter_filter]
        apply List.filter_congr; intro i hi; rw [List.mem_range] at hi
        simp [hi, Bool.and_comm]
      have hNegILen : negI.length = I.card := by
        rw [hNegIEq, filter_range_length_eq_card (fun i : Fin (r ^ 9) =>
          (!(f (xs i)) && mask i) && (decide (l.val ≤ i.val) && decide (i.val ≤ h.val)))]
        congr 1; ext i
        simp only [I, N, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Fin.le_def]
      let Vpos := posIdx0.map (fun i => phiEx0[i]?.getD [])
      let Vneg := negI.map (fun i => (phiEx0[i]?.getD []).map (fun z => -z))
      let V := Vpos ++ Vneg
      have hVlen : ∀ v ∈ V, v.length = D := by
        intro v hv
        rw [List.mem_append] at hv
        rcases hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨i, hi, rfl⟩
          have hilt : i < r ^ 9 := List.mem_range.mp (List.mem_filter.mp hi).1
          rw [hPhiGet ⟨i, hilt⟩, phiVecList_length, List.length_ofFn]
        · rcases List.mem_map.mp hv2 with ⟨i, hi, rfl⟩
          rw [hNegIEq, List.mem_filter, List.mem_range] at hi
          rw [List.length_map, hPhiGet ⟨i, hi.1⟩, phiVecList_length, List.length_ofFn]
      have hVbound : ∀ v ∈ V, ∀ k : Fin D, |v[k.val]?.getD 0| ≤ 1 := by
        intro v hv k
        rw [List.mem_append] at hv
        rcases hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨i, hi, rfl⟩
          have hilt : i < r ^ 9 := List.mem_range.mp (List.mem_filter.mp hi).1
          rw [hPhiGet ⟨i, hilt⟩, phiVecList_ofFn_getElem?]
          exact phiVec_abs_le_one (xs ⟨i, hilt⟩) k
        · rcases List.mem_map.mp hv2 with ⟨i, hi, rfl⟩
          rw [hNegIEq, List.mem_filter, List.mem_range] at hi
          rw [hPhiGet ⟨i, hi.1⟩]
          have hlt : k.val < (phiVecList (List.ofFn (xs ⟨i, hi.1⟩))).length := by
            rw [phiVecList_length, List.length_ofFn]; exact k.isLt
          rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, abs_neg]
          have hget : (phiVecList (List.ofFn (xs ⟨i, hi.1⟩)))[k.val] = phiVec n (xs ⟨i, hi.1⟩) k := by
            have := phiVecList_ofFn_getElem? (xs ⟨i, hi.1⟩) k
            rwa [List.getElem?_eq_getElem hlt, Option.getD_some] at this
          rw [hget]
          exact phiVec_abs_le_one (xs ⟨i, hi.1⟩) k
      obtain ⟨cInt, hcInt⟩ := Q_eq_dot_phiVec L
      have hFeas : ∃ c₀ : Fin D → ℝ, ∀ v ∈ V, 0 < ∑ k : Fin D, c₀ k * (v[k.val]?.getD 0 : ℝ) := by
        refine ⟨fun k => (cInt k : ℝ), fun v hv => ?_⟩
        rw [List.mem_append] at hv
        rcases hv with hv1 | hv2
        · rcases List.mem_map.mp hv1 with ⟨i, hi, rfl⟩
          rw [List.mem_filter, List.mem_range] at hi
          obtain ⟨hilt, hfi⟩ := hi
          rw [dif_pos hilt] at hfi
          have hposZ : (0 : ℤ) < ∑ k : Fin D, cInt k * phiVec n (xs ⟨i, hilt⟩) k := by
            rw [← hcInt (xs ⟨i, hilt⟩)]; exact hLpos ⟨i, hilt⟩ hfi
          have hposR : (0 : ℝ) < ∑ k : Fin D, (cInt k : ℝ) * (phiVec n (xs ⟨i, hilt⟩) k : ℝ) := by
            exact_mod_cast hposZ
          simpa [hPhiGet ⟨i, hilt⟩, phiVecList_ofFn_getElem?] using hposR
        · rcases List.mem_map.mp hv2 with ⟨i, hi, rfl⟩
          rw [hNegIEq, List.mem_filter, List.mem_range] at hi
          obtain ⟨hilt, hcond⟩ := hi
          rw [dif_pos hilt, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, decide_eq_true_eq] at hcond
          have hiI : (⟨i, hilt⟩ : Fin (r ^ 9)) ∈ I := by
            simp only [I, N, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            exact ⟨⟨hcond.1.1, hcond.1.2⟩, hcond.2.1, hcond.2.2⟩
          have hnegZ : ∑ k : Fin D, cInt k * phiVec n (xs ⟨i, hilt⟩) k < 0 := by
            rw [← hcInt (xs ⟨i, hilt⟩)]; exact hLneg ⟨i, hilt⟩ hiI
          have hposZ : (0 : ℤ) < ∑ k : Fin D, cInt k * (-phiVec n (xs ⟨i, hilt⟩) k) := by
            have : ∑ k : Fin D, cInt k * (-phiVec n (xs ⟨i, hilt⟩) k) =
                -(∑ k : Fin D, cInt k * phiVec n (xs ⟨i, hilt⟩) k) := by
              rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
            omega
          have hposR : (0 : ℝ) < ∑ k : Fin D, (cInt k : ℝ) * ((-phiVec n (xs ⟨i, hilt⟩) k : ℤ) : ℝ) := by
            exact_mod_cast hposZ
          refine lt_of_lt_of_eq hposR (Finset.sum_congr rfl fun k _ => ?_)
          rw [hPhiGet ⟨i, hilt⟩]
          have hlt : k.val < (phiVecList (List.ofFn (xs ⟨i, hilt⟩))).length := by
            rw [phiVecList_length, List.length_ofFn]; exact k.isLt
          rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
          have hget : (phiVecList (List.ofFn (xs ⟨i, hilt⟩)))[k.val] = phiVec n (xs ⟨i, hilt⟩) k := by
            have := phiVecList_ofFn_getElem? (xs ⟨i, hilt⟩) k
            rwa [List.getElem?_eq_getElem hlt, Option.getD_some] at this
          rw [hget]
      have hEll := ellipsoid_finds_separator hDge3 V hVlen hVbound hFeas
      dsimp only at hEll
      set Xw := (ellipsoidRunInt D S Mcap V (ellIters D)).1
      have hXwEq : (ellipsoidRunIntAux (List.range D) D S Mcap r0SqS V (List.replicate (ellIters D) true)).1 = Xw := by
        rw [ellipsoidRunIntAux_eq]
      have hOkPos : listAll (posIdx0.map (fun i => decide (0 < dotInt Xw (phiEx0[i]?.getD [])))) = true := by
        rw [listAll_map_eq_all, List.all_eq_true]
        intro i hi; simp only [decide_eq_true_eq]
        exact hEll.2.2 (phiEx0[i]?.getD []) (List.mem_append_left _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
      have hOkCap : listAll (Xw.map (fun z => decide (z.natAbs ≤ Mcap))) = true := by
        rw [listAll_map_eq_all, List.all_eq_true]; intro z hz
        simp only [decide_eq_true_eq]; exact hEll.2.1 z hz
      have hKeepLe : countBool (negIdx0.map (fun i => decide (0 < dotInt Xw (phiEx0[i]?.getD [])))) + r ^ 3 ≤ N.card := by
        have hkeepEq : countBool (negIdx0.map (fun i => decide (0 < dotInt Xw (phiEx0[i]?.getD [])))) =
            (N.filter (fun i => decide (0 < dotInt Xw (phiVecList (List.ofFn (xs i)))) = true)).card := by
          have hmap : negIdx0.map (fun i => decide (0 < dotInt Xw (phiEx0[i]?.getD []))) =
              negIdx0.map (fun i => if hi : i < r ^ 9 then decide (0 < dotInt Xw (phiVecList (List.ofFn (xs ⟨i, hi⟩)))) else false) := by
            apply List.map_congr_left; intro i hi
            have hilt : i < r ^ 9 := List.mem_range.mp (List.mem_filter.mp hi).1
            rw [dif_pos hilt, hPhiGet ⟨i, hilt⟩]
          rw [hmap]
          dsimp only [negIdx0]
          rw [countBool_map_filter_range
            (fun i : Fin (r ^ 9) => !(f (xs i)) && mask i)
            (fun i : Fin (r ^ 9) => decide (0 < dotInt Xw (phiVecList (List.ofFn (xs i)))))]
          congr 1; ext i
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
        rw [hkeepEq]
        have hDisjSub : N.filter (fun i => decide (0 < dotInt Xw (phiVecList (List.ofFn (xs i)))) = true) ⊆ N \ I := by
          intro i hi
          rw [Finset.mem_filter, decide_eq_true_eq] at hi
          rw [Finset.mem_sdiff]
          refine ⟨hi.1, fun hiI => ?_⟩
          have hiNegI : i.val ∈ negI := by
            rw [hNegIEq, List.mem_filter, List.mem_range]
            refine ⟨i.isLt, ?_⟩
            rw [dif_pos i.isLt]
            have h1 := Finset.mem_filter.mp hiI
            have h2 := Finset.mem_filter.mp h1.1
            simp [h2.2.1, h2.2.2, Fin.le_def.mp h1.2.1, Fin.le_def.mp h1.2.2]
          have hnegPos : 0 < dotInt Xw ((phiEx0[i.val]?.getD []).map (fun z => -z)) :=
            hEll.2.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨i.val, hiNegI, rfl⟩))
          rw [dotInt_map_neg, hPhiGet i] at hnegPos
          omega
        have hCardSub := Finset.card_le_card hDisjSub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)] at hCardSub
        have hIsubN : I.card ≤ N.card := Finset.card_le_card (Finset.filter_subset _ _)
        calc (N.filter (fun i => decide (0 < dotInt Xw (phiVecList (List.ofFn (xs i)))) = true)).card + r ^ 3
            ≤ (N.card - I.card) + I.card := Nat.add_le_add hCardSub hIcard
          _ = N.card := Nat.sub_add_cancel hIsubN
      intro hEmpty
      have hMem : Xw ∈ cands := by
        rw [List.mem_flatMap]
        refine ⟨l.val, List.mem_range.mpr l.isLt, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨h.val, List.mem_range.mpr h.isLt, ?_⟩
        rw [if_pos (decide_eq_true hlh)]
        dsimp only
        have hNegIge : decide (r ^ 3 ≤ negI.length) = true := decide_eq_true (hNegILen ▸ hIcard)
        change Xw ∈ if decide (r ^ 3 ≤ negI.length) = true then _ else []
        rw [if_pos hNegIge]
        have hXwEq' : (ellipsoidRunIntAux (List.range D) D S Mcap r0SqS
            (posIdx0.map (fun i => phiEx0[i]?.getD []) ++
              (negIdx0.flatMap (fun i => if decide (l.val ≤ i) && decide (i ≤ h.val) then [i] else [])).map
                (fun i => (phiEx0[i]?.getD []).map (fun z => -z)))
            (List.replicate (ellIters D) true)).1 = Xw := hXwEq
        rw [hXwEq', if_pos]
        · exact List.mem_singleton_self Xw
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hEll.1, hOkCap⟩, hOkPos⟩, hKeepLe⟩
      rw [hEmpty] at hMem; simp at hMem
    -- Extract the first valid candidate `Xout := cands.headD []`
    obtain ⟨Xout, restC, hCandsEq⟩ := List.exists_cons_of_ne_nil hCandsNe
    have hXoutMem : Xout ∈ cands := hCandsEq ▸ List.mem_cons_self ..
    rw [List.mem_flatMap] at hXoutMem
    obtain ⟨l, _, hMem1⟩ := hXoutMem
    rw [List.mem_flatMap] at hMem1
    obtain ⟨h, _, hMem2⟩ := hMem1
    dsimp only at hMem2
    split_ifs at hMem2 with hlh hnegI hAllOk
    · rw [List.mem_singleton] at hMem2
      rw [← hMem2] at hAllOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, listAll_map_eq_all, List.all_eq_true] at hAllOk
      obtain ⟨⟨⟨hXlen, hXcap⟩, hXpos⟩, hXneg⟩ := hAllOk
      have hHead : cands.headD [] = Xout := by rw [hCandsEq]; rfl
      rw [hHead]
      -- Show `([true] ++ encIntVec Xout).length ≤ r`
      have hSlenLeR : ([true] ++ encIntVec Xout).length ≤ r := by
        have hEnc := encIntVec_length_le Xout (ellCapExp D) hXcap
        rw [hXlen] at hEnc
        have hD3 : 1 + D * (2 * (1300 * D * D) + 7) ≤ 2608 * D ^ 3 := by
          have h1 : D ^ 3 = D * D * D := by ring
          have h2 : 1 + 7 * D ≤ 8 * (D * D * D) := by nlinarith
          have h3 : D * (2 * (1300 * D * D) + 7) = 2600 * (D * D * D) + 7 * D := by ring
          rw [h1, h3]; omega
        have hD3n6 : 2608 * D ^ 3 ≤ 100000 * (n + B + 1) ^ 6 := by
          have hD3le : D ^ 3 ≤ 27 * n ^ 6 := by
            calc D ^ 3 ≤ (3 * n * n) ^ 3 := Nat.pow_le_pow_left hDle3n2 3
              _ = 27 * n ^ 6 := by ring
          have hn6 : n ^ 6 ≤ (n + B + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
          omega
        have hLen1 : ([true] ++ encIntVec Xout).length = 1 + (encIntVec Xout).length := by simp [Nat.add_comm]
        unfold ellCapExp at hEnc
        have hPoly : 100000 * (n + B + 1) ^ 6 ≤ r := hPolyR
        omega
      have hgEq : ∀ x : Cube n,
          (G_H2 (tuple [List.ofFn (fun i : Fin r => ([true] ++ encIntVec Xout)[i.val]?.getD false),
            List.ofFn x])).head?.getD false =
            decide (0 < dotInt Xout (phiVecList (List.ofFn x))) := fun x =>
        G_H2_linear Xout hXlen hSlenLeR x
      have hKeepEq : countBool (negIdx0.map (fun i => decide (0 < dotInt Xout (phiEx0[i]?.getD [])))) =
          (N.filter (fun i =>
            (G_H2 (tuple [List.ofFn (fun j : Fin r => ([true] ++ encIntVec Xout)[j.val]?.getD false),
              List.ofFn (xs i)])).head?.getD false = true)).card := by
        have hmap : negIdx0.map (fun i => decide (0 < dotInt Xout (phiEx0[i]?.getD []))) =
            negIdx0.map (fun i => if hi : i < r ^ 9 then decide (0 < dotInt Xout (phiVecList (List.ofFn (xs ⟨i, hi⟩)))) else false) := by
          apply List.map_congr_left; intro i hi
          have hilt : i < r ^ 9 := List.mem_range.mp (List.mem_filter.mp hi).1
          rw [dif_pos hilt, hPhiGet ⟨i, hilt⟩]
        rw [hmap]
        dsimp only [negIdx0]
        rw [countBool_map_filter_range
          (fun i : Fin (r ^ 9) => !(f (xs i)) && mask i)
          (fun i : Fin (r ^ 9) => decide (0 < dotInt Xout (phiVecList (List.ofFn (xs i)))))]
        congr 1; ext i
        simp only [N, hgEq (xs i), Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
      rw [hKeepEq] at hXneg
      refine ⟨fun i hfi => ?_, fun _ => ?_, fun _ => hXneg⟩
      · rw [hgEq (xs i), decide_eq_true_eq]
        have hiPos : i.val ∈ posIdx0 := by
          rw [List.mem_filter, List.mem_range]; exact ⟨i.isLt, by simp [i.isLt, hfi]⟩
        simpa [hPhiGet i] using hXpos i.val hiPos
      · have hr3pos : 0 < r ^ 3 := by positivity
        omega
    all_goals simp at hMem2

end OMA.TwoHalfH2.Main

theorem OMA.solution : OMA.R_g_learn_two_halfspaces_distribution_free_R1.H2 :=
  OMA.TwoHalfH2.Main.prove_H2
