import OMAReductions.R_cqa_primary_key_dichotomy_R1
import Mathlib

/-!
Hardness Direction for Self-Join-Free Consistent Query Answering under Primary Keys

Proves `OMA.R_cqa_primary_key_dichotomy_R1.H3`:
For any self-join-free boolean conjunctive query `q` under primary keys, if there exists a
well-typed database `D` on which `q` is certain yet Duplicator wins the width-`|q|` game,
then every language in `coNP` polynomial-time reduces to `CertainLang ar key q`.

Architecture:
- Part 1: `PolyTimeLib` + `RawBits` <-> `TM2ComputableInPolyTime` bridge (`OMA.CqaPKH3.PT`,
  `OMA.CqaPKH3.PolyBridge`), plus `IsPolyTime` encoders for `encNat`, `encNatList`, `encFactList`.
- Part 2: Koutris-Wijsen attack graph (`OMA.CqaPKH3.AttackGraph`):
  - Theorem 1: No strong cycle + width-`|q|` Duplicator strategy implies a counter-repair
    (Unattacked Combination Lemma + Unique-Block Forcing Lemma + Unbranching Walk Lemma).
  - Theorem 2: Any strong cycle yields a strong pair `(F, G)` with `F ~> G`, `keyVars F ⊄ V_G`,
    and a path from `G` avoiding `U(G)` into `(vars F ∪ U(F)) \ U(G)`.
- Part 3: Polynomial-time reduction from `MonoUNSAT` to `CertainLang ar key q` via a strong
  pair `(F, G)` (`OMA.CqaPKH3.MonoReduction`).
- Part 4: Micro-step `FinTM2` Cook-Levin compiler to `MonoCNF` (`OMA.CqaPKH3.CookLevin`)
  and `theorem OMA.solution`.
-/

-- Step cqa-primary-key-dichotomy.R1.H3: hypothesis H3 of reduction cqa-primary-key-dichotomy.R1
-- Credit: @fullstackzach

namespace OMA.CqaPKH3.PT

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
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

/--
A function is polynomial-time computable when it is `IsPolyTimeWithEncoding`
for the canonical `Bool`-alphabet encodings of its domain and codomain
as given by the `BitstringEncoding` typeclass.
-/
def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

/-- The identity function is polynomial-time computable. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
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
  }⟩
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
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let C : FoldData := ⟨F.tm,G.tm,F.inputAlphabet,F.outputAlphabet,G.inputAlphabet,G.outputAlphabet⟩
  let P := Polynomial.X + F.time * Polynomial.C (maxPushes F.tm)
  refine ⟨{
    tm := C.pipeTM
    inputAlphabet := F.inputAlphabet
    outputAlphabet := G.outputAlphabet
    time := F.time + Polynomial.C 2 * P + Polynomial.C 3 + G.time.comp P
    outputsFun := fun x => ?_
  }⟩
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
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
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
            time := 1, outputsFun := fun b => ⟨⟨1,?_⟩,by simp⟩ }⟩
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
  }⟩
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
  }⟩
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
  }⟩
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
  rcases hg with ⟨M⟩
  refine ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun a => ?_
  }⟩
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
theorem isPolyTime_intToNat : IsPolyTime Int.toNat :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intNegToNat : IsPolyTime (fun z : ℤ => (-z).toNat) :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun z : ℤ => (z.toNat, (-z).toNat))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intFromPair : IsPolyTime (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => (p.1 - p.2, p.2 - p.1)) :=
    isPolyTime_pair isPolyTime_subNat
      (combineP isPolyTime_snd isPolyTime_fst isPolyTime_subNat)
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro ⟨a, b⟩
  change bitEncode ((((a : ℤ) - (b : ℤ)).toNat, (-((a : ℤ) - (b : ℤ))).toNat)) =
    bitEncode (a - b, b - a)
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_natToInt : IsPolyTime (fun n : ℕ => (n : ℤ)) := by
  have h1 : IsPolyTime (fun n : ℕ => (n, (0 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (0 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro n
  change bitEncode (((n : ℤ).toNat, (-(n : ℤ)).toNat)) = bitEncode (n, (0 : ℕ))
  congr 1; ext <;> dsimp only <;> omega
theorem isPolyTime_negInt : IsPolyTime (fun z : ℤ => -z) := by
  have h1 : IsPolyTime (fun z : ℤ => ((-z).toNat, z.toNat)) :=
    isPolyTime_pair isPolyTime_intNegToNat isPolyTime_intToNat
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((-z).toNat, (-(-z)).toNat)) = bitEncode ((-z).toNat, z.toNat)
  rw [neg_neg]
theorem isPolyTime_addInt : IsPolyTime (fun p : ℤ × ℤ => p.1 + p.2) := by
  have hPos : IsPolyTime (fun p : ℤ × ℤ => p.1.toNat + p.2.toNat) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat)
        (isPolyTime_comp isPolyTime_snd isPolyTime_intToNat)
      isPolyTime_addNat
  have hNeg : IsPolyTime (fun p : ℤ × ℤ => (-p.1).toNat + (-p.2).toNat) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat)
      isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((p.1.toNat + p.2.toNat : ℕ) : ℤ) - ((((-p.1).toNat + (-p.2).toNat : ℕ) : ℤ))) =
      (fun p : ℤ × ℤ => p.1 + p.2) := by
    funext ⟨a, b⟩; omega
  exact heq ▸ h1
theorem isPolyTime_subInt : IsPolyTime (fun p : ℤ × ℤ => p.1 - p.2) := by
  have h1 : IsPolyTime (fun p : ℤ × ℤ => p.1 + (-p.2)) :=
    combineP isPolyTime_fst (isPolyTime_comp isPolyTime_snd isPolyTime_negInt)
      isPolyTime_addInt
  have heq : (fun p : ℤ × ℤ => p.1 + (-p.2)) = (fun p : ℤ × ℤ => p.1 - p.2) := by
    funext ⟨a, b⟩; ring
  exact heq ▸ h1
theorem isPolyTime_mulInt : IsPolyTime (fun p : ℤ × ℤ => p.1 * p.2) := by
  let aPos : ℤ × ℤ → ℕ := fun p => p.1.toNat
  let aNeg : ℤ × ℤ → ℕ := fun p => (-p.1).toNat
  let bPos : ℤ × ℤ → ℕ := fun p => p.2.toNat
  let bNeg : ℤ × ℤ → ℕ := fun p => (-p.2).toNat
  have haPos : IsPolyTime aPos := isPolyTime_comp isPolyTime_fst isPolyTime_intToNat
  have haNeg : IsPolyTime aNeg :=
    isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat
  have hbPos : IsPolyTime bPos := isPolyTime_comp isPolyTime_snd isPolyTime_intToNat
  have hbNeg : IsPolyTime bNeg :=
    isPolyTime_comp (f := Prod.snd) (g := fun z : ℤ => (-z).toNat) isPolyTime_snd isPolyTime_intNegToNat
  have hPP : IsPolyTime (fun p => aPos p * bPos p) := combineP haPos hbPos isPolyTime_mulNat
  have hNN : IsPolyTime (fun p => aNeg p * bNeg p) := combineP haNeg hbNeg isPolyTime_mulNat
  have hPN : IsPolyTime (fun p => aPos p * bNeg p) := combineP haPos hbNeg isPolyTime_mulNat
  have hNP : IsPolyTime (fun p => aNeg p * bPos p) := combineP haNeg hbPos isPolyTime_mulNat
  have hPos : IsPolyTime (fun p => aPos p * bPos p + aNeg p * bNeg p) :=
    combineP hPP hNN isPolyTime_addNat
  have hNeg : IsPolyTime (fun p => aPos p * bNeg p + aNeg p * bPos p) :=
    combineP hPN hNP isPolyTime_addNat
  have h1 : IsPolyTime (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) :=
    combineP hPos hNeg isPolyTime_intFromPair
  have heq : (fun p : ℤ × ℤ =>
      ((aPos p * bPos p + aNeg p * bNeg p : ℕ) : ℤ) -
        ((aPos p * bNeg p + aNeg p * bPos p : ℕ) : ℤ)) =
      (fun p : ℤ × ℤ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.toNat : ℤ) - ((-a).toNat : ℤ) := by omega
    have hb : b = (b.toNat : ℤ) - ((-b).toNat : ℤ) := by omega
    conv_rhs => rw [ha, hb]
    push_cast [aPos, aNeg, bPos, bNeg]
    ring
  exact heq ▸ h1
theorem isPolyTime_intNatAbs : IsPolyTime Int.natAbs := by
  have h1 : IsPolyTime (fun z : ℤ => z.toNat + (-z).toNat) :=
    combineP isPolyTime_intToNat isPolyTime_intNegToNat isPolyTime_addNat
  have heq : (fun z : ℤ => z.toNat + (-z).toNat) = Int.natAbs := by
    funext z; omega
  exact heq ▸ h1
theorem isPolyTime_ratNum : IsPolyTime Rat.num :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_fst (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_ratDen : IsPolyTime Rat.den :=
  isPolyTime_of_bitEncode_eq_dom isPolyTime_snd (enc := fun q : ℚ => (q.num, q.den))
    (fun _ => rfl) (fun _ => rfl)
theorem isPolyTime_intCastRat : IsPolyTime (fun z : ℤ => (z : ℚ)) := by
  have h1 : IsPolyTime (fun z : ℤ => (z, (1 : ℕ))) :=
    isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro z
  change bitEncode (((z : ℚ).num, (z : ℚ).den)) = bitEncode (z, (1 : ℕ))
  simp
theorem isPolyTime_natToRat : IsPolyTime (fun n : ℕ => (n : ℚ)) :=
  isPolyTime_comp (f := fun n : ℕ => (n : ℤ)) (g := fun z : ℤ => (z : ℚ))
    isPolyTime_natToInt isPolyTime_intCastRat
theorem isPolyTime_negRat : IsPolyTime (fun q : ℚ => -q) := by
  have h1 : IsPolyTime (fun q : ℚ => (-q.num, q.den)) :=
    isPolyTime_pair (isPolyTime_comp isPolyTime_ratNum isPolyTime_negInt) isPolyTime_ratDen
  refine isPolyTime_of_bitEncode_eq_cod h1 ?_
  intro q
  change bitEncode (((-q).num, (-q).den)) = bitEncode (-q.num, q.den)
  simp
private lemma rat_div_nat_num_den (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    let g := Nat.gcd z.natAbs d
    let qNum : ℤ := if (-z).toNat = 0 then ((z.toNat / g : ℕ) : ℤ) else -(((-z).toNat / g : ℕ) : ℤ)
    let qDen : ℕ := d / g
    ((z : ℚ) / (d : ℚ)).num = qNum ∧ ((z : ℚ) / (d : ℚ)).den = qDen := by
  rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat, Nat.gcd_comm d, if_neg hd, if_neg hd]
  refine ⟨?_,rfl⟩
  by_cases h : 0 ≤ z
  · have hz : z = (z.toNat : ℤ) := by omega
    simp [show (-z).toNat = 0 by omega]
    conv_lhs => lhs; rw [hz]
    simp
  · have hz : z = -(((-z).toNat : ℕ) : ℤ) := by omega
    have abs : (-z).toNat = z.natAbs := by omega
    have dvd : ((z.natAbs.gcd d : ℕ) : ℤ) ∣ (((-z).toNat : ℕ) : ℤ) := by
      exact_mod_cast (abs ▸ Nat.gcd_dvd_left z.natAbs d : z.natAbs.gcd d ∣ (-z).toNat)
    simp [show (-z).toNat ≠ 0 by omega]
    conv_lhs => lhs; rw [hz]
    rw [Int.neg_ediv_of_dvd dvd]
    simp

theorem isPolyTime_divIntRat : IsPolyTime (fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) := by
  let gFn : ℤ × ℕ → ℕ := fun p => Nat.gcd p.1.natAbs p.2
  have hgFn : IsPolyTime gFn :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intNatAbs) isPolyTime_snd
      isPolyTime_gcdNat
  have hCondD0 : IsPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0)) :=
    combineP isPolyTime_snd (isPolyTime_const 0) isPolyTime_eqNat
  have hCondNeg : IsPolyTime (fun p : ℤ × ℕ => decide ((-p.1).toNat = 0)) :=
    combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
        (isPolyTime_const 0)
      isPolyTime_eqNat
  have hPosNum : IsPolyTime (fun p : ℤ × ℕ => ((p.1.toNat / gFn p : ℕ) : ℤ)) :=
    isPolyTime_comp (f := fun p : ℤ × ℕ => p.1.toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
      (combineP (isPolyTime_comp isPolyTime_fst isPolyTime_intToNat) hgFn
        isPolyTime_divNat)
      isPolyTime_natToInt
  have hNegNum : IsPolyTime (fun p : ℤ × ℕ => -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_comp
      (isPolyTime_comp (f := fun p : ℤ × ℕ => (-p.1).toNat / gFn p) (g := fun n : ℕ => (n : ℤ))
        (combineP (isPolyTime_comp (f := Prod.fst) (g := fun z : ℤ => (-z).toNat) isPolyTime_fst isPolyTime_intNegToNat)
            hgFn
          isPolyTime_divNat)
        isPolyTime_natToInt)
      isPolyTime_negInt
  have hNum : IsPolyTime (fun p : ℤ × ℕ =>
      if decide (p.2 = 0) then (0 : ℤ)
      else if decide ((-p.1).toNat = 0) then ((p.1.toNat / gFn p : ℕ) : ℤ)
      else -((((-p.1).toNat / gFn p : ℕ) : ℤ))) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (0 : ℤ)) (isPolyTime_ite hCondNeg hPosNum hNegNum)
  have hDen : IsPolyTime (fun p : ℤ × ℕ => if decide (p.2 = 0) then (1 : ℕ) else p.2 / gFn p) :=
    isPolyTime_ite hCondD0 (isPolyTime_const (1 : ℕ))
      (combineP isPolyTime_snd hgFn isPolyTime_divNat)
  refine isPolyTime_of_bitEncode_eq_cod (isPolyTime_pair hNum hDen) ?_
  intro ⟨z, d⟩
  change bitEncode (((z : ℚ) / (d : ℚ)).num, ((z : ℚ) / (d : ℚ)).den) = bitEncode _
  by_cases hd : d = 0
  · subst hd; simp
  · obtain ⟨hn, hd'⟩ := rat_div_nat_num_den z d hd
    simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, hn, hd', gFn, decide_eq_true_eq]
theorem isPolyTime_subRat : IsPolyTime (fun p : ℚ × ℚ => p.1 - p.2) := by
  have hAnum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.2.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hBnum : IsPolyTime (fun p : ℚ × ℚ => p.2.num * (p.1.den : ℤ)) :=
    combineP (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
        (isPolyTime_comp (f := fun p : ℚ × ℚ => p.1.den) (g := fun n : ℕ => (n : ℤ))
          (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen) isPolyTime_natToInt)
      isPolyTime_mulInt
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ)) :=
    combineP hAnum hBnum isPolyTime_subInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * (p.2.den : ℤ) - p.2.num * (p.1.den : ℤ) : ℤ) : ℚ) /
        ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 - p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    conv_rhs => rw [ha, hb]
    push_cast
    field_simp
  exact heq ▸ h1
theorem isPolyTime_mulRat : IsPolyTime (fun p : ℚ × ℚ => p.1 * p.2) := by
  have hNum : IsPolyTime (fun p : ℚ × ℚ => p.1.num * p.2.num) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratNum)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratNum)
      isPolyTime_mulInt
  have hDen : IsPolyTime (fun p : ℚ × ℚ => p.1.den * p.2.den) :=
    combineP (isPolyTime_comp isPolyTime_fst isPolyTime_ratDen)
        (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen)
      isPolyTime_mulNat
  have h1 := combineP hNum hDen isPolyTime_divIntRat
  have heq : (fun p : ℚ × ℚ =>
      ((p.1.num * p.2.num : ℤ) : ℚ) / ((p.1.den * p.2.den : ℕ) : ℚ)) =
      (fun p : ℚ × ℚ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have ha : a = (a.num : ℚ) / (a.den : ℚ) := (Rat.num_div_den a).symm
    have hb : b = (b.num : ℚ) / (b.den : ℚ) := (Rat.num_div_den b).symm
    conv_rhs => rw [ha, hb]
    push_cast
    ring
  exact heq ▸ h1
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
end PolyTimeRatLib

end
end OMA.CqaPKH3.PT

/-! ## Part 1B: Bridge to `OMA.S_cqa_primary_key_dichotomy` (`InP`, `PolyReduces`) -/

namespace OMA.CqaPKH3.PolyBridge

open Computability Turing StateTransition OMA.CqaPKH3.PT
open OMA.CqaPKH3.PT.BitstringEncoding
open OMA.CqaPKH3.PT.ComplexityTheory
open OMA.CqaPKH3.PT.PolyTimeLib
open OMA.CqaPKH3.PT.PolyTimeRatLib

private structure RawBits where
  val : List Bool

private instance : BitstringEncoding RawBits where
  encode x := x.val
  decode l := some ⟨l⟩
  decode_encode _ := rfl

lemma bitEncode_bool_len (b : Bool) : (bitEncode b).length = 1 := rfl

lemma bitEncode_pair_len {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  rw [bitEncode_pair, List.length_append, length_delimit]

lemma bitEncode_fst_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_snd_le {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode b).length ≤ (bitEncode (a, b)).length := by
  rw [bitEncode_pair_len]; omega

lemma bitEncode_listBool_len (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, bitEncode_bool_len, ih, List.length_cons]
    omega

lemma bitEncode_list_len_le {α : Type} [BitstringEncoding α] (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, (bitEncode x).length ≤ M) :
    (bitEncode xs).length ≤ xs.length * (2 * M + 1) := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons x t ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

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
  }⟩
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

private theorem isPolyTime_listBoolToRaw : IsPolyTime (fun l : List Bool => RawBits.mk l) := by
  refine ⟨{
    tm := listBoolToRawTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun s => ?_
  }⟩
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
  rw [List.length_reverse, bitEncode_listBool_len]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem isPolyTime_of_tm2Bool {f : List Bool → Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f)) :
    IsPolyTime f := by
  rcases hf with ⟨M⟩
  have hfRaw : IsPolyTime (fun x : RawBits => f x.val) :=
    ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => M.outputsFun x.val
    }⟩
  exact isPolyTime_comp (f := fun l : List Bool => RawBits.mk l)
    (g := fun x : RawBits => f x.val) isPolyTime_listBoolToRaw hfRaw

theorem tm2Bool_of_isPolyTime {f : List Bool → Bool} (hf : IsPolyTime f) :
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode f) := by
  have hcomp : IsPolyTime (fun x : RawBits => f x.val) :=
    isPolyTime_comp isPolyTime_rawToListBool hf
  rcases hcomp with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }⟩

theorem isPolyTime_of_tm2List {f : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f)) :
    IsPolyTime f := by
  rcases hf with ⟨M⟩
  have hfRaw : IsPolyTime (fun x : RawBits => RawBits.mk (f x.val)) :=
    ⟨{
      tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := fun x => M.outputsFun x.val
    }⟩
  have h1 : IsPolyTime (fun l : List Bool => RawBits.mk (f l)) :=
    isPolyTime_comp (f := fun l : List Bool => RawBits.mk l)
      (g := fun x : RawBits => RawBits.mk (f x.val)) isPolyTime_listBoolToRaw hfRaw
  exact isPolyTime_comp (f := fun l : List Bool => RawBits.mk (f l))
    (g := fun x : RawBits => x.val) h1 isPolyTime_rawToListBool

theorem tm2List_of_isPolyTime {f : List Bool → List Bool} (hf : IsPolyTime f) :
    Nonempty (TM2ComputableInPolyTime (encodingList Bool).encode (encodingList Bool).encode f) := by
  have hcomp : IsPolyTime (fun x : RawBits => RawBits.mk (f x.val)) :=
    isPolyTime_comp (isPolyTime_comp isPolyTime_rawToListBool hf) isPolyTime_listBoolToRaw
  rcases hcomp with ⟨M⟩
  exact ⟨{
    tm := M.tm
    inputAlphabet := M.inputAlphabet
    outputAlphabet := M.outputAlphabet
    time := M.time
    outputsFun := fun s => M.outputsFun ⟨s⟩
  }⟩

end OMA.CqaPKH3.PolyBridge

/-! ## Part 2: Koutris-Wijsen Attack Graph, Width-`|q|` Completeness, and Strong Pairs -/

namespace OMA.CqaPKH3.AttackGraph

open OMA.S_cqa_primary_key_dichotomy
open OMA.R_cqa_primary_key_dichotomy_R1.Query

section Basics

variable {n : ℕ}

def atomVars (A : Term n) : Finset ℕ := A.2.toFinset

def keyVars (key : Fin n → Finset ℕ) (A : Term n) : Finset ℕ :=
  (key A.1).image (fun i => A.2.getD i 0)

def queryVars (Q : Finset (Term n)) : Finset ℕ := Q.biUnion atomVars

lemma keyVars_subset_atomVars {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R) {A : Term n} (hA : A.2.length = ar A.1) :
    keyVars key A ⊆ atomVars A := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  have hlt : i < A.2.length := hA.symm ▸ hkey A.1 i hi
  rw [atomVars, List.mem_toFinset, List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt

lemma keyEqual_map_iff {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R) {A : Term n} (hA : A.2.length = ar A.1)
    (μ₁ μ₂ : ℕ → ℕ) :
    KeyEqual key (A.1, A.2.map μ₁) (A.1, A.2.map μ₂) ↔
      ∀ x ∈ keyVars key A, μ₁ x = μ₂ x := by
  constructor
  · rintro ⟨_, h⟩ x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hlt : i < A.2.length := hA.symm ▸ hkey A.1 i hi
    have heq := h i hi
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq] at heq
    rw [List.getD_eq_getElem _ _ hlt]
    exact heq
  · intro h
    refine ⟨rfl, fun i hi => ?_⟩
    have hlt : i < A.2.length := hA.symm ▸ hkey A.1 i hi
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq]
    have hx : A.2[i] ∈ keyVars key A :=
      Finset.mem_image.mpr ⟨i, hi, List.getD_eq_getElem _ _ hlt⟩
    exact h _ hx

lemma map_eq_iff_atomVars {A : Term n} (μ₁ μ₂ : ℕ → ℕ) :
    (A.1, A.2.map μ₁) = (A.1, A.2.map μ₂) ↔ ∀ x ∈ atomVars A, μ₁ x = μ₂ x := by
  simp only [Prod.mk.injEq, true_and, List.map_inj_left, atomVars, List.mem_toFinset]

def fdStep (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (Y : Finset ℕ) : Finset ℕ :=
  Y ∪ (Q.filter (fun A => keyVars key A ⊆ Y)).biUnion atomVars

def fdClosure (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ) : Finset ℕ :=
  (fdStep key Q)^[Q.card] (K ∪ X)

lemma subset_fdStep (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (Y : Finset ℕ) :
    Y ⊆ fdStep key Q Y := Finset.subset_union_left

lemma fdStep_mono (key : Fin n → Finset ℕ) {Q₁ Q₂ : Finset (Term n)} (hQ : Q₁ ⊆ Q₂)
    {Y₁ Y₂ : Finset ℕ} (hY : Y₁ ⊆ Y₂) :
    fdStep key Q₁ Y₁ ⊆ fdStep key Q₂ Y₂ := by
  apply Finset.union_subset_union hY
  intro x hx
  rcases Finset.mem_biUnion.mp hx with ⟨A, hA, hxA⟩
  rcases Finset.mem_filter.mp hA with ⟨hAQ, hkeyA⟩
  exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hQ hAQ, hkeyA.trans hY⟩, hxA⟩

lemma fdStep_iter_mono (key : Fin n → Finset ℕ) {Q₁ Q₂ : Finset (Term n)} (hQ : Q₁ ⊆ Q₂)
    (m : ℕ) {Y₁ Y₂ : Finset ℕ} (hY : Y₁ ⊆ Y₂) :
    (fdStep key Q₁)^[m] Y₁ ⊆ (fdStep key Q₂)^[m] Y₂ := by
  induction m generalizing Y₁ Y₂ with
  | zero => exact hY
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (fdStep_mono key hQ hY)

lemma subset_fdStep_iter (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (m : ℕ) (Y : Finset ℕ) :
    Y ⊆ (fdStep key Q)^[m] Y := by
  induction m with
  | zero => exact Finset.Subset.refl _
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_fdStep key Q _)

lemma fdStep_iter_le (key : Fin n → Finset ℕ) (Q : Finset (Term n)) {a b : ℕ} (hab : a ≤ b)
    (Y : Finset ℕ) :
    (fdStep key Q)^[a] Y ⊆ (fdStep key Q)^[b] Y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply]
  exact subset_fdStep_iter key Q d _

lemma fdStep_fdClosure (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ) :
    fdStep key Q (fdClosure key Q K X) = fdClosure key Q K X := by
  let f := fdStep key Q
  let g : ℕ → Finset ℕ := fun m => f^[m] (K ∪ X)
  let fired : ℕ → Finset (Term n) := fun m => Q.filter (fun A => atomVars A ⊆ g m)
  have hfix : ∀ m, g (m + 1) = g m → ∀ k ≥ m, g k = g m := by
    intro m hm k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
      have : g (m + (d + 1)) = f (g (m + d)) := by
        simp only [g, ← Nat.add_assoc, Function.iterate_succ_apply']
      rw [this, ih (by omega)]
      simpa only [g, Function.iterate_succ_apply'] using hm
  have hgrow : ∀ m, g (m + 1) ≠ g m → (fired m).card < (fired (m + 1)).card := by
    intro m hne
    have hsub : g m ⊆ g (m + 1) := by
      simpa only [g, Function.iterate_succ_apply'] using subset_fdStep key Q (g m)
    have hfsub : fired m ⊆ fired (m + 1) := fun A hA => by
      rcases Finset.mem_filter.mp hA with ⟨hAQ, hAs⟩
      exact Finset.mem_filter.mpr ⟨hAQ, hAs.trans hsub⟩
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hfsub, fun heq => hne ?_⟩
    apply Finset.Subset.antisymm _ hsub
    intro x hx
    simp only [g, Function.iterate_succ_apply', f, fdStep, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter] at hx
    rcases hx with hx | ⟨A, ⟨hAQ, hkeyA⟩, hxA⟩
    · exact hx
    · have hAin : A ∈ fired (m + 1) := by
        refine Finset.mem_filter.mpr ⟨hAQ, fun y hy => ?_⟩
        simp only [g, Function.iterate_succ_apply', f, fdStep, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_filter]
        exact Or.inr ⟨A, ⟨hAQ, hkeyA⟩, hy⟩
      rw [← heq] at hAin
      exact (Finset.mem_filter.mp hAin).2 hxA
  by_contra hne
  have hall : ∀ m ≤ Q.card, g (m + 1) ≠ g m := by
    intro m hm heq
    have h1 := hfix m heq Q.card hm
    have h2 := hfix m heq (Q.card + 1) (by omega)
    exact hne (by simpa only [fdClosure, g, f, Function.iterate_succ_apply'] using h2.trans h1.symm)
  have hcard : ∀ m ≤ Q.card + 1, m ≤ (fired m).card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt := hgrow m (hall m (by omega))
      have hle := ih (by omega)
      omega
  have hleQ : (fired (Q.card + 1)).card ≤ Q.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hge := hcard (Q.card + 1) le_rfl
  omega

lemma subset_fdClosure_left (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ) :
    K ⊆ fdClosure key Q K X :=
  Finset.subset_union_left.trans (subset_fdStep_iter key Q Q.card (K ∪ X))

lemma subset_fdClosure_right (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ) :
    X ⊆ fdClosure key Q K X :=
  Finset.subset_union_right.trans (subset_fdStep_iter key Q Q.card (K ∪ X))

lemma fdClosure_closed (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ)
    {A : Term n} (hA : A ∈ Q) (hk : keyVars key A ⊆ fdClosure key Q K X) :
    atomVars A ⊆ fdClosure key Q K X := by
  intro x hx
  rw [← fdStep_fdClosure key Q K X]
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hk⟩, hx⟩)

lemma fdClosure_ind (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ)
    (P : ℕ → Prop)
    (hK : ∀ x ∈ K, P x) (hX : ∀ x ∈ X, P x)
    (hstep : ∀ A ∈ Q, (∀ x ∈ keyVars key A, P x) → ∀ x ∈ atomVars A, P x) :
    ∀ x ∈ fdClosure key Q K X, P x := by
  have hiter : ∀ m, ∀ x ∈ (fdStep key Q)^[m] (K ∪ X), P x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hK x h
      · exact hX x h
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases Finset.mem_union.mp hx with h | h
      · exact ih x h
      · rcases Finset.mem_biUnion.mp h with ⟨A, hA, hxA⟩
        rcases Finset.mem_filter.mp hA with ⟨hAQ, hkeyA⟩
        exact hstep A hAQ (fun y hy => ih y (hkeyA hy)) x hxA
  exact hiter Q.card

lemma fdClosure_subset_of_closed (key : Fin n → Finset ℕ) (Q : Finset (Term n))
    (K X Z : Finset ℕ)
    (hK : K ⊆ Z) (hX : X ⊆ Z)
    (hstep : ∀ A ∈ Q, keyVars key A ⊆ Z → atomVars A ⊆ Z) :
    fdClosure key Q K X ⊆ Z :=
  fdClosure_ind key Q K X (fun x => x ∈ Z) hK hX (fun _ hA hk => hstep _ hA hk)

lemma fdClosure_mono (key : Fin n → Finset ℕ) {Q₁ Q₂ : Finset (Term n)} (hQ : Q₁ ⊆ Q₂)
    {K₁ K₂ X₁ X₂ : Finset ℕ} (hK : K₁ ⊆ K₂) (hX : X₁ ⊆ X₂) :
    fdClosure key Q₁ K₁ X₁ ⊆ fdClosure key Q₂ K₂ X₂ :=
  fdClosure_subset_of_closed key Q₁ K₁ X₁ _
    (hK.trans (subset_fdClosure_left key Q₂ K₂ X₂))
    (hX.trans (subset_fdClosure_right key Q₂ K₂ X₂))
    (fun _ hA hk => fdClosure_closed key Q₂ K₂ X₂ (hQ hA) hk)

lemma fdClosure_idem (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X : Finset ℕ) :
    fdClosure key Q K (fdClosure key Q K X) = fdClosure key Q K X := by
  apply Finset.Subset.antisymm
  · exact fdClosure_subset_of_closed key Q K _ _
      (subset_fdClosure_left key Q K X) (Finset.Subset.refl _)
      (fun A hA hk => fdClosure_closed key Q K X hA hk)
  · exact subset_fdClosure_right key Q K _

lemma fdClosure_trans (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K X Y : Finset ℕ)
    (h : Y ⊆ fdClosure key Q K X) :
    fdClosure key Q K Y ⊆ fdClosure key Q K X := by
  calc fdClosure key Q K Y
      ⊆ fdClosure key Q K (fdClosure key Q K X) :=
        fdClosure_mono key (Finset.Subset.refl _) (Finset.Subset.refl _) h
    _ = fdClosure key Q K X := fdClosure_idem key Q K X

lemma fdClosure_union_left (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K₁ K₂ X : Finset ℕ) :
    fdClosure key Q (K₁ ∪ K₂) X = fdClosure key Q K₁ (K₂ ∪ X) := by
  simp only [fdClosure, Finset.union_assoc]

lemma fdClosure_erase_of_subset (key : Fin n → Finset ℕ) (Q : Finset (Term n))
    (K X : Finset ℕ) {F : Term n} (hF : atomVars F ⊆ K ∪ X) :
    fdClosure key (Q.erase F) K X = fdClosure key Q K X := by
  apply Finset.Subset.antisymm
  · exact fdClosure_mono key (Finset.erase_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _)
  · apply fdClosure_subset_of_closed key Q K X _
      (subset_fdClosure_left key _ K X) (subset_fdClosure_right key _ K X)
    intro A hA hk
    by_cases hAF : A = F
    · subst hAF
      exact hF.trans (Finset.union_subset (subset_fdClosure_left key _ K X)
        (subset_fdClosure_right key _ K X))
    · exact fdClosure_closed key (Q.erase F) K X (Finset.mem_erase.mpr ⟨hAF, hA⟩) hk

/-- Variable-sharing adjacency outside a blocked variable set `U`. -/
def VarStep (Q : Finset (Term n)) (U : Finset ℕ) (A B : Term n) : Prop :=
  A ∈ Q ∧ B ∈ Q ∧ ∃ x ∈ atomVars A, x ∈ atomVars B ∧ x ∉ U

def VarPath (Q : Finset (Term n)) (U : Finset ℕ) (A B : Term n) : Prop :=
  Relation.ReflTransGen (VarStep Q U) A B

lemma varPath_symm {Q : Finset (Term n)} {U : Finset ℕ} {A B : Term n}
    (h : VarPath Q U A B) : VarPath Q U B A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨h1, h2, x, hx1, hx2, hxU⟩
    exact Relation.ReflTransGen.head ⟨h2, h1, x, hx2, hx1, hxU⟩ ih

lemma varPath_mono {Q₁ Q₂ : Finset (Term n)} {U₁ U₂ : Finset ℕ}
    (hQ : Q₁ ⊆ Q₂) (hU : U₂ ⊆ U₁) {A B : Term n} (h : VarPath Q₁ U₁ A B) :
    VarPath Q₂ U₂ A B := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨h1, h2, x, hx1, hx2, hxU⟩
    exact Relation.ReflTransGen.tail ih ⟨hQ h1, hQ h2, x, hx1, hx2, fun h => hxU (hU h)⟩

/-- Key 4-line FD-Closure Path Lemma: if `V` is FD-closed under `Q` and `z ∈ cl(Q, K, X) \ V`
with `K ⊆ V`, then there exists an atom `A ∈ Q` containing `z` reachable from some atom in `Q`
(Wait: or directly from some variable in `X \ V`) via a `VarPath` avoiding `V`. -/
lemma fdClosure_varPath_outside (key : Fin n → Finset ℕ) (Q : Finset (Term n))
    (K X V : Finset ℕ) (hKV : K ⊆ V)
    (hVclosed : ∀ A ∈ Q, keyVars key A ⊆ V → atomVars A ⊆ V)
    (hkeySub : ∀ A ∈ Q, keyVars key A ⊆ atomVars A) :
    ∀ z ∈ fdClosure key Q K X, z ∉ V →
      z ∈ X ∨ ∃ A ∈ Q, ∃ B ∈ Q, (∃ x ∈ X, x ∈ atomVars A ∧ x ∉ V) ∧
        z ∈ atomVars B ∧ VarPath Q V A B := by
  have hP : ∀ z ∈ fdClosure key Q K X,
      z ∉ V →
        z ∈ X ∨ ∃ A ∈ Q, ∃ B ∈ Q, (∃ x ∈ X, x ∈ atomVars A ∧ x ∉ V) ∧
          z ∈ atomVars B ∧ VarPath Q V A B := by
    apply fdClosure_ind key Q K X
    · intro z hz hnot; exact absurd (hKV hz) hnot
    · intro z hz _; exact Or.inl hz
    · intro C hCQ ih z hzC hzV
      have hnotk : ¬ (keyVars key C ⊆ V) := fun hk => hzV (hVclosed C hCQ hk hzC)
      rw [Finset.not_subset] at hnotk
      obtain ⟨y, hyk, hyV⟩ := hnotk
      have hyC : y ∈ atomVars C := hkeySub C hCQ hyk
      rcases ih y hyk hyV with hyX | ⟨A, hAQ, B, hBQ, hxA, hyB, hpath⟩
      · exact Or.inr ⟨C, hCQ, C, hCQ, ⟨y, hyX, hyC, hyV⟩, hzC, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨A, hAQ, C, hCQ, hxA, hzC,
          Relation.ReflTransGen.tail hpath ⟨hBQ, hCQ, y, hyB, hyC, hyV⟩⟩
  exact hP

/-- Koutris-Wijsen attack relation. -/
def Attack (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ)
    (F G : Term n) : Prop :=
  F ∈ Q ∧ G ∈ Q ∧ F ≠ G ∧ VarPath Q (fdClosure key (Q.erase F) K (keyVars key F)) F G

def WeakAttack (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ)
    (F G : Term n) : Prop :=
  Attack key Q K F G ∧ keyVars key G ⊆ fdClosure key Q K (keyVars key F)

def StrongAttack (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ)
    (F G : Term n) : Prop :=
  Attack key Q K F G ∧ ¬ (keyVars key G ⊆ fdClosure key Q K (keyVars key F))

def HasStrongCycle (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ) : Prop :=
  ∃ F G, StrongAttack key Q K F G ∧ Relation.ReflTransGen (Attack key Q K) G F

lemma attack_exists_var_target {key : Fin n → Finset ℕ} {Q : Finset (Term n)} {K : Finset ℕ}
    {F G : Term n} (h : Attack key Q K F G) :
    ∃ x ∈ atomVars G, x ∉ fdClosure key (Q.erase F) K (keyVars key F) := by
  rcases h with ⟨_, _, hne, hpath⟩
  cases hpath with
  | refl => exact absurd rfl hne
  | tail _ hstep =>
    rcases hstep with ⟨_, _, x, _, hxG, hxU⟩
    exact ⟨x, hxG, hxU⟩

lemma attack_keyVars_not_subset_U {key : Fin n → Finset ℕ} {Q : Finset (Term n)} {K : Finset ℕ}
    {F G : Term n} (h : Attack key Q K F G) :
    ¬ (keyVars key G ⊆ fdClosure key (Q.erase F) K (keyVars key F)) := by
  intro hk
  obtain ⟨x, hxG, hxU⟩ := attack_exists_var_target h
  have hGmem : G ∈ Q.erase F := Finset.mem_erase.mpr ⟨h.2.2.1.symm, h.2.1⟩
  exact hxU (fdClosure_closed key (Q.erase F) K (keyVars key F) hGmem hk hxG)

lemma attack_mono_freeze {key : Fin n → Finset ℕ} {Q₁ Q₂ : Finset (Term n)} {K₁ K₂ : Finset ℕ}
    (hQ : Q₁ ⊆ Q₂) (hK : K₁ ⊆ K₂)
    (hdel : ∀ A ∈ Q₂ \ Q₁, atomVars A ⊆ K₂)
    {F G : Term n} (h : Attack key Q₁ K₂ F G) :
    Attack key Q₂ K₁ F G := by
  rcases h with ⟨hF, hG, hne, hpath⟩
  refine ⟨hQ hF, hQ hG, hne, varPath_mono hQ ?_ hpath⟩
  apply fdClosure_subset_of_closed key (Q₂.erase F) K₁ (keyVars key F) _
    (hK.trans (subset_fdClosure_left key _ K₂ _))
    (subset_fdClosure_right key _ K₂ _)
  intro A hA hk
  rcases Finset.mem_erase.mp hA with ⟨hAF, hAQ₂⟩
  by_cases hAQ₁ : A ∈ Q₁
  · exact fdClosure_closed key (Q₁.erase F) K₂ (keyVars key F)
      (Finset.mem_erase.mpr ⟨hAF, hAQ₁⟩) hk
  · exact (hdel A (Finset.mem_sdiff.mpr ⟨hAQ₂, hAQ₁⟩)).trans (subset_fdClosure_left key _ K₂ _)

lemma strongAttack_mono_freeze {key : Fin n → Finset ℕ} {Q₁ Q₂ : Finset (Term n)} {K₁ K₂ : Finset ℕ}
    (hQ : Q₁ ⊆ Q₂) (hK : K₁ ⊆ K₂)
    (hdel : ∀ A ∈ Q₂ \ Q₁, atomVars A ⊆ K₂)
    {F G : Term n} (h : StrongAttack key Q₁ K₂ F G) :
    StrongAttack key Q₂ K₁ F G := by
  refine ⟨attack_mono_freeze hQ hK hdel h.1, fun hk => h.2 ?_⟩
  refine hk.trans ?_
  apply fdClosure_subset_of_closed key Q₂ K₁ (keyVars key F) _
    (hK.trans (subset_fdClosure_left key Q₁ K₂ _))
    (subset_fdClosure_right key Q₁ K₂ _)
  intro A hA hAk
  by_cases hAQ₁ : A ∈ Q₁
  · exact fdClosure_closed key Q₁ K₂ (keyVars key F) hAQ₁ hAk
  · exact (hdel A (Finset.mem_sdiff.mpr ⟨hA, hAQ₁⟩)).trans (subset_fdClosure_left key Q₁ K₂ _)

lemma noStrongCycle_mono_freeze {key : Fin n → Finset ℕ} {Q₁ Q₂ : Finset (Term n)} {K₁ K₂ : Finset ℕ}
    (hQ : Q₁ ⊆ Q₂) (hK : K₁ ⊆ K₂)
    (hdel : ∀ A ∈ Q₂ \ Q₁, atomVars A ⊆ K₂)
    (hno : ¬ HasStrongCycle key Q₂ K₁) :
    ¬ HasStrongCycle key Q₁ K₂ := by
  rintro ⟨F, G, hS, hP⟩
  have hP' : Relation.ReflTransGen (Attack key Q₂ K₁) G F := by
    clear hS
    induction hP with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (attack_mono_freeze hQ hK hdel h)
  exact hno ⟨F, G, strongAttack_mono_freeze hQ hK hdel hS, hP'⟩

end Basics

/-! ### Source SCC and FD-Equivalence Class `E_C` -/

section SourceSCC

variable {n : ℕ}

/-- Every finite nonempty directed graph has a source strongly connected component. -/
lemma exists_source_scc {α : Type*} [DecidableEq α] (V : Finset α) (R : α → α → Prop)
    (hne : V.Nonempty) :
    ∃ C ⊆ V, C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen R x y) ∧
      (∀ x ∈ V, ∀ y ∈ C, R x y → x ∈ C) := by
  classical
  let reach (x : α) : Finset α := V.filter (fun y => Relation.ReflTransGen R y x)
  have hmem : ∀ x ∈ V, x ∈ reach x := fun x hx =>
    Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
  obtain ⟨x₀, hx₀V, hmin⟩ := V.exists_min_image (fun x => (reach x).card) hne
  let C := reach x₀
  refine ⟨C, Finset.filter_subset _ _, ⟨x₀, hmem x₀ hx₀V⟩, ?_, ?_⟩
  · intro x hx y hy
    have hxV : x ∈ V := (Finset.mem_filter.mp hx).1
    have hxTo : Relation.ReflTransGen R x x₀ := (Finset.mem_filter.mp hx).2
    have hsub : reach x ⊆ reach x₀ := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hzV, hzTo⟩
      exact Finset.mem_filter.mpr ⟨hzV, hzTo.trans hxTo⟩
    have hcard : (reach x₀).card ≤ (reach x).card := hmin x hxV
    have heq : reach x = reach x₀ := Finset.eq_of_subset_of_card_le hsub hcard
    have hyx : y ∈ reach x := heq.symm ▸ hy
    have h_yx : Relation.ReflTransGen R y x := (Finset.mem_filter.mp hyx).2
    -- Wait: we need x ->* y, which comes symmetrically from `reach y = reach x₀`!
    have hyV : y ∈ V := (Finset.mem_filter.mp hy).1
    have hyTo : Relation.ReflTransGen R y x₀ := (Finset.mem_filter.mp hy).2
    have hsubY : reach y ⊆ reach x₀ := fun z hz => by
      rcases Finset.mem_filter.mp hz with ⟨hzV, hzTo⟩
      exact Finset.mem_filter.mpr ⟨hzV, hzTo.trans hyTo⟩
    have heqY : reach y = reach x₀ := Finset.eq_of_subset_of_card_le hsubY (hmin y hyV)
    have hx' : x ∈ reach y := heqY.symm ▸ (show x ∈ reach x₀ from hx)
    exact (Finset.mem_filter.mp hx').2
  · intro x hxV y hyC hxy
    have hyTo : Relation.ReflTransGen R y x₀ := (Finset.mem_filter.mp hyC).2
    exact Finset.mem_filter.mpr ⟨hxV, Relation.ReflTransGen.head hxy hyTo⟩

/-- Key structural theorem for `E_C = { A ∈ Q | cl(Q, K, keyVars A) = V_C }` when `Q` has no strong cycle. -/
lemma exists_unattacked_keyEquiv_class {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {Q : Finset (Term n)} (hwt : ∀ A ∈ Q, A.2.length = ar A.1)
    {K : Finset ℕ} (hno : ¬ HasStrongCycle key Q K) (hne : Q.Nonempty) :
    ∃ E ⊆ Q, E.Nonempty ∧
      (∀ A ∈ E, ∀ B ∈ E, fdClosure key Q K (keyVars key A) = fdClosure key Q K (keyVars key B)) ∧
      (∀ G ∈ Q \ E, ∀ A ∈ E, ¬ Attack key Q K G A) ∧
      (∀ G ∈ Q \ E, ∀ A ∈ E, keyVars key G ⊆ fdClosure key Q K (keyVars key A) →
        ∀ F ∈ E, ¬ (keyVars key F ⊆ fdClosure key ((Q \ E).erase G) K (keyVars key G))) := by
  classical
  obtain ⟨C, hCQ, hCne, hCscc, hCsrc⟩ := exists_source_scc Q (Attack key Q K) hne
  obtain ⟨F₀, hF₀C⟩ := hCne
  let VC := fdClosure key Q K (keyVars key F₀)
  have hC_cl : ∀ F ∈ C, fdClosure key Q K (keyVars key F) = VC := by
    have hweak : ∀ x ∈ C, ∀ y ∈ C, Attack key Q K x y →
        keyVars key y ⊆ fdClosure key Q K (keyVars key x) := by
      intro x hx y hy hxy
      by_contra hstr
      exact hno ⟨x, y, ⟨hxy, hstr⟩, hCscc y hy x hx⟩
    have hreach : ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (Attack key Q K) x y →
        fdClosure key Q K (keyVars key y) ⊆ fdClosure key Q K (keyVars key x) := by
      intro x hx y hy hp
      induction hp with
      | refl => exact Finset.Subset.refl _
      | @tail b c hxb hbc ih =>
        have hbC : b ∈ C := by
          -- Every intermediate vertex on a path from x ∈ C to c ∈ C is in C (source SCC!)
          exact hCsrc b hbc.1 c hy hbc
        exact (fdClosure_trans key Q K _ _ (hweak b hbC c hy hbc)).trans (ih hbC)
    intro F hF
    exact Finset.Subset.antisymm (hreach F₀ hF₀C F hF (hCscc F₀ hF₀C F hF))
      (hreach F hF F₀ hF₀C (hCscc F hF F₀ hF₀C))
  let E := Q.filter (fun A => fdClosure key Q K (keyVars key A) = VC)
  have hCE : C ⊆ E := fun F hF => Finset.mem_filter.mpr ⟨hCQ hF, hC_cl F hF⟩
  have hEQ : E ⊆ Q := Finset.filter_subset _ _
  have hEcl : ∀ A ∈ E, fdClosure key Q K (keyVars key A) = VC := fun A hA =>
    (Finset.mem_filter.mp hA).2
  refine ⟨E, hEQ, ⟨F₀, hCE hF₀C⟩, fun A hA B hB => (hEcl A hA).trans (hEcl B hB).symm, ?_, ?_⟩
  · -- Prove `∀ G ∈ Q \ E, ∀ A ∈ E, ¬ Attack key Q K G A`
    intro G hG A hA hGA
    rcases Finset.mem_sdiff.mp hG with ⟨hGQ, hGnE⟩
    have hAQ : A ∈ Q := hEQ hA
    let UG := fdClosure key (Q.erase G) K (keyVars key G)
    let W := Q.filter (fun H => VarPath Q UG A H)
    have hAW : A ∈ W := Finset.mem_filter.mpr ⟨hAQ, Relation.ReflTransGen.refl⟩
    have hGW : G ∈ W := Finset.mem_filter.mpr ⟨hGQ, varPath_symm hGA.2.2.2⟩
    have hG_att_W : ∀ H ∈ W, H ≠ G → Attack key Q K G H := fun H hHW hHG =>
      ⟨hGQ, (Finset.mem_filter.mp hHW).1, hHG.symm, hGA.2.2.2.trans (Finset.mem_filter.mp hHW).2⟩
    have hF₀nW : F₀ ∉ W := by
      intro hF₀W
      have hneGF₀ : F₀ ≠ G := fun heq => hGnE (heq ▸ hCE hF₀C)
      have hGF₀ := hG_att_W F₀ hF₀W hneGF₀
      exact hGnE (hCE (hCsrc G hGQ F₀ hF₀C hGF₀))
    by_cases hF₀U : keyVars key F₀ ⊆ UG
    · -- `keyVars F₀ ⊆ UG` implies `VC ⊆ cl(Q, K, keyVars G)`
      have hVCsub : VC ⊆ fdClosure key Q K (keyVars key G) := by
        have hUGsub : UG ⊆ fdClosure key Q K (keyVars key G) :=
          fdClosure_mono key (Finset.erase_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _)
        exact fdClosure_trans key Q K _ _ (hF₀U.trans hUGsub)
      -- Could `keyVars A ⊆ UG`? No, because `G ↝ A` implies `keyVars A ⊄ UG`!
      have hAnU : ¬ (keyVars key A ⊆ UG) := attack_keyVars_not_subset_U hGA
      -- Since `keyVars A ⊆ VC = cl(Q, K, keyVars F₀)` and `keyVars A ⊄ UG`, `G` must fire in `VC`!
      have hkeyGsubVC : keyVars key G ⊆ VC := by
        by_contra hGnVC
        have hVCeq : VC = fdClosure key (Q.erase G) K (keyVars key F₀) := by
          apply Finset.Subset.antisymm
          · apply fdClosure_subset_of_closed key Q K (keyVars key F₀) _
              (subset_fdClosure_left key _ K _) (subset_fdClosure_right key _ K _)
            intro H hHQ hHk
            by_cases hHG : H = G
            · subst hHG
              have hsub : fdClosure key (Q.erase H) K (keyVars key F₀) ⊆ VC :=
                fdClosure_mono key (Finset.erase_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _)
              exact absurd (hHk.trans hsub) hGnVC
            · exact fdClosure_closed key (Q.erase G) K (keyVars key F₀)
                (Finset.mem_erase.mpr ⟨hHG, hHQ⟩) hHk
          · exact fdClosure_mono key (Finset.erase_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _)
        have hVCinUG : VC ⊆ UG := by
          rw [hVCeq]
          exact fdClosure_trans key (Q.erase G) K (keyVars key G) (keyVars key F₀) hF₀U
        exact hAnU ((subset_fdClosure_right key Q K (keyVars key A)).trans
          ((hEcl A hA).symm ▸ hVCinUG))
      have hGclSubVC : fdClosure key Q K (keyVars key G) ⊆ VC :=
        fdClosure_trans key Q K _ _ hkeyGsubVC
      exact hGnE (Finset.mem_filter.mpr ⟨hGQ, Finset.Subset.antisymm hGclSubVC hVCsub⟩)
    · -- `keyVars F₀ ⊄ UG`: show `cl(Q, K, keyVars A) ⊆ UG ∪ queryVars W` and `queryVars W ∩ atomVars F₀ ⊆ UG`!
      have hF₀not : ¬ (keyVars key F₀ ⊆ UG) := hF₀U
      have hdisj : ∀ H ∈ Q \ W, ∀ x ∈ atomVars H, x ∈ queryVars W → x ∈ UG := by
        intro H hH x hxH hxW
        rcases Finset.mem_sdiff.mp hH with ⟨hHQ, hHnW⟩
        rcases Finset.mem_biUnion.mp hxW with ⟨H', hH'W, hxH'⟩
        by_contra hxU
        exact hHnW (Finset.mem_filter.mpr ⟨hHQ,
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hH'W).2
            ⟨(Finset.mem_filter.mp hH'W).1, hHQ, x, hxH', hxH, hxU⟩⟩)
      have hclSub : fdClosure key Q K (keyVars key A) ⊆ UG ∪ queryVars W := by
        apply fdClosure_subset_of_closed key Q K (keyVars key A) _
          ((subset_fdClosure_left key _ K _).trans Finset.subset_union_left)
          ((keyVars_subset_atomVars hkey (hwt A hAQ)).trans
            ((Finset.subset_biUnion_of_mem atomVars hAW).trans Finset.subset_union_right))
        intro H hHQ hHk
        by_cases hHW : H ∈ W
        · exact (Finset.subset_biUnion_of_mem atomVars hHW).trans Finset.subset_union_right
        · have hHsubU : keyVars key H ⊆ UG := by
            intro x hx
            rcases Finset.mem_union.mp (hHk hx) with hxU | hxW
            · exact hxU
            · exact hdisj H (Finset.mem_sdiff.mpr ⟨hHQ, hHW⟩) x
                (keyVars_subset_atomVars hkey (hwt H hHQ) hx) hxW
          have hHG : H ≠ G := fun heq => hHW (heq ▸ hGW)
          exact (fdClosure_closed key (Q.erase G) K (keyVars key G)
            (Finset.mem_erase.mpr ⟨hHG, hHQ⟩) hHsubU).trans Finset.subset_union_left
      apply hF₀not
      intro x hxF₀
      have hxVC : x ∈ fdClosure key Q K (keyVars key A) := by
        rw [hEcl A hA]
        exact subset_fdClosure_right key Q K (keyVars key F₀) hxF₀
      rcases Finset.mem_union.mp (hclSub hxVC) with hxU | hxW
      · exact hxU
      · exact hdisj F₀ (Finset.mem_sdiff.mpr ⟨hCQ hF₀C, hF₀nW⟩) x
          (keyVars_subset_atomVars hkey (hwt F₀ (hCQ hF₀C)) hxF₀) hxW
  · -- Prove `∀ G ∈ Q \ E, ∀ A ∈ E, keyVars G ⊆ cl(Q, K, keyVars A) → ∀ F ∈ E, keyVars F ⊄ cl((Q \ E).erase G, K, keyVars G)`
    intro G hG A hA hGk F hF hFk
    rcases Finset.mem_sdiff.mp hG with ⟨hGQ, hGnE⟩
    have hVC1 : fdClosure key Q K (keyVars key G) ⊆ VC := by
      rw [← hEcl A hA]
      exact fdClosure_trans key Q K _ _ hGk
    have hVC2 : VC ⊆ fdClosure key Q K (keyVars key G) := by
      rw [← hEcl F hF]
      have hsub : fdClosure key ((Q \ E).erase G) K (keyVars key G) ⊆
          fdClosure key Q K (keyVars key G) :=
        fdClosure_mono key ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
          (Finset.Subset.refl _) (Finset.Subset.refl _)
      exact fdClosure_trans key Q K _ _ (hFk.trans hsub)
    exact hGnE (Finset.mem_filter.mpr ⟨hGQ, Finset.Subset.antisymm hVC1 hVC2⟩)

end SourceSCC

/-! ### Theorem 1: No Strong Cycle Implies Completeness of the Width-`|Q|` Game -/

section WidthCompleteness

variable {n : ℕ}

def SatisfiesFixed (Q : Finset (Term n)) (K : Finset ℕ) (α : ℕ → ℕ)
    (r : Finset (Term n)) : Prop :=
  ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧ ∀ A ∈ Q, (A.1, A.2.map μ) ∈ r

def CertainFixed (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ)
    (α : ℕ → ℕ) (D : Finset (Term n)) : Prop :=
  ∀ r, IsRepair key D r → SatisfiesFixed Q K α r

def WinStrat (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (K : Finset ℕ)
    (α : ℕ → ℕ) (D : Finset (Term n)) (L : Finset (Term n) → Prop) : Prop :=
  L ∅ ∧ ∀ S, L S → S ⊆ D → S.card ≤ Q.card →
    ¬ SatisfiesFixed Q K α S ∧ ∀ u ∈ D, ∃ v ∈ D, KeyEqual key u v ∧
      ∀ T ⊆ insert v S, T.card ≤ Q.card → L T

/-- Any winning strategy can be replaced by a downward-closed winning strategy. -/
lemma winStrat_downward {key : Fin n → Finset ℕ} {Q : Finset (Term n)} {K : Finset ℕ}
    {α : ℕ → ℕ} {D : Finset (Term n)} {L : Finset (Term n) → Prop}
    (hL : WinStrat key Q K α D L) :
    ∃ L' : Finset (Term n) → Prop,
      WinStrat key Q K α D L' ∧ ∀ T S, T ⊆ S → L' S → L' T := by
  let L' : Finset (Term n) → Prop := fun T => ∃ S, T ⊆ S ∧ S ⊆ D ∧ S.card ≤ Q.card ∧ L S
  refine ⟨L', ⟨⟨∅, Finset.Subset.refl _, Finset.empty_subset _, Nat.zero_le _, hL.1⟩, ?_⟩, ?_⟩
  · rintro S₀ ⟨S, hS₀S, hSD, hScard, hLS⟩ _ _
    obtain ⟨hnosat, hresp⟩ := hL.2 S hLS hSD hScard
    refine ⟨?_, ?_⟩
    · rintro ⟨μ, hμK, hμS₀⟩
      exact hnosat ⟨μ, hμK, fun A hA => hS₀S (hμS₀ A hA)⟩
    · intro u hu
      obtain ⟨v, hvD, huv, hstay⟩ := hresp u hu
      refine ⟨v, hvD, huv, fun T hT hTcard => ?_⟩
      have hTin : T ⊆ insert v S := hT.trans (Finset.insert_subset_insert v hS₀S)
      exact ⟨T, Finset.Subset.refl _, hTin.trans (Finset.insert_subset hvD hSD), hTcard,
        hstay T hTin hTcard⟩
  · rintro T S hTS ⟨S', hSS', hS'D, hS'card, hLS'⟩
    exact ⟨S', hTS.trans hSS', hS'D, hS'card, hLS'⟩

/-- Replacing one fact in a repair by a key-equal fact in `D` yields a repair of `D`. -/
lemma repair_swap {key : Fin n → Finset ℕ} {D r : Finset (Term n)}
    (hr : IsRepair key D r) {u₁ u₂ : Term n}
    (hu₁ : u₁ ∈ r) (hu₂ : u₂ ∈ D) (heq : KeyEqual key u₁ u₂) :
    IsRepair key D (insert u₂ (r.erase u₁)) := by
  rw [repair_iff] at hr ⊢
  refine ⟨Finset.insert_subset hu₂ ((Finset.erase_subset _ _).trans hr.1), ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hvr, hxv⟩ := hr.2.1 x hx
    by_cases hvu₁ : v = u₁
    · subst hvu₁
      exact ⟨u₂, Finset.mem_insert_self _ _, chain hxv heq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvu₁, hvr⟩), hxv⟩
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
    · rfl
    · rcases Finset.mem_erase.mp hy' with ⟨hne, hyr⟩
      exact absurd (hr.2.2 y hyr u₁ hu₁ (chain (swap hxy) (swap heq))) hne
    · rcases Finset.mem_erase.mp hx' with ⟨hne, hxr⟩
      exact absurd (hr.2.2 x hxr u₁ hu₁ (chain hxy (swap heq))) hne
    · exact hr.2.2 x (Finset.mem_of_mem_erase hx') y (Finset.mem_of_mem_erase hy') hxy

/-- Single-block flip distance induction: if `r₁, r₂` are repairs of `D` and `P` holds at `r₁`
and fails at `r₂`, there exist adjacent repairs differing on one block where `P` flips. -/
lemma exists_adjacent_repair_flip {key : Fin n → Finset ℕ} {D : Finset (Term n)}
    (P : Finset (Term n) → Prop)
    {r₁ r₂ : Finset (Term n)} (hr₁ : IsRepair key D r₁) (hr₂ : IsRepair key D r₂)
    (h1 : P r₁) (h2 : ¬ P r₂) :
    ∃ r : Finset (Term n), ∃ u₁ ∈ r, ∃ u₂ ∈ D,
      IsRepair key D r ∧ KeyEqual key u₁ u₂ ∧ u₁ ≠ u₂ ∧
      P r ∧ ¬ P (insert u₂ (r.erase u₁)) := by
  classical
  suffices ∀ m, ∀ r₁, IsRepair key D r₁ → (r₁ \ r₂).card = m → P r₁ →
      ∃ r : Finset (Term n), ∃ u₁ ∈ r, ∃ u₂ ∈ D,
        IsRepair key D r ∧ KeyEqual key u₁ u₂ ∧ u₁ ≠ u₂ ∧
        P r ∧ ¬ P (insert u₂ (r.erase u₁)) by
    exact this (r₁ \ r₂).card r₁ hr₁ rfl h1
  intro m
  induction m with
  | zero =>
    intro r₁ hr₁ hcard hP1
    have hsub : r₁ ⊆ r₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have heq : r₁ = r₂ := by
      apply Finset.Subset.antisymm hsub
      intro u hu
      obtain ⟨v, hvr₁, huv⟩ := (hr₁.2 u (hr₂.1 hu)).exists
      have hvu : v = u := unique_key hr₂ (hsub hvr₁) hu (swap huv)
      exact hvu ▸ hvr₁
    exact absurd (heq ▸ hP1) h2
  | succ m ih =>
    intro r₁ hr₁ hcard hP1
    have hne : (r₁ \ r₂).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u₁, hu₁diff⟩ := hne
    rcases Finset.mem_sdiff.mp hu₁diff with ⟨hu₁r₁, hu₁nr₂⟩
    obtain ⟨u₂, hu₂r₂, heq12⟩ := (hr₂.2 u₁ (hr₁.1 hu₁r₁)).exists
    have hne12 : u₁ ≠ u₂ := fun h => hu₁nr₂ (h ▸ hu₂r₂)
    let r₁' := insert u₂ (r₁.erase u₁)
    have hr₁' : IsRepair key D r₁' := repair_swap hr₁ hu₁r₁ (hr₂.1 hu₂r₂) heq12
    by_cases hP' : P r₁'
    · have hsdiff : r₁' \ r₂ = (r₁ \ r₂).erase u₁ := by
        ext x
        simp only [r₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hxr₁⟩, hxnr₂⟩
          · exact absurd hu₂r₂ hxnr₂
          · exact ⟨hne, hxr₁, hxnr₂⟩
        · rintro ⟨hne, hxr₁, hxnr₂⟩
          exact ⟨Or.inr ⟨hne, hxr₁⟩, hxnr₂⟩
      have hcard' : (r₁' \ r₂).card = m := by
        rw [hsdiff, Finset.card_erase_of_mem hu₁diff, hcard]; omega
      exact ih r₁' hr₁' hcard' hP'
    · exact ⟨r₁, u₁, hu₁r₁, u₂, hr₂.1 hu₂r₂, hr₁, heq12, hne12, hP1, hP'⟩

/-- Unattacked Combination Lemma (20 lines): combines counter-repairs of `D_rest` across
disjoint sets of `E`-matches when `E ⊆ Q` is unattacked from `Q \ E`. -/
lemma unattacked_combine {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {Q E : Finset (Term n)} (hEQ : E ⊆ Q)
    (hwt : ∀ A ∈ Q, A.2.length = ar A.1)
    (hsjf : ∀ A ∈ Q, ∀ B ∈ Q, A.1 = B.1 → A = B)
    {K : Finset ℕ} {α : ℕ → ℕ}
    (hunatt : ∀ G ∈ Q \ E, ∀ F ∈ E, ¬ Attack key Q K G F)
    {P D_rest : Finset (Term n)}
    (hPcon : IsRepair key P P)
    (hP_sym : ∀ u ∈ P, ∃ A ∈ E, u.1 = A.1)
    (hD_sym : ∀ u ∈ D_rest, ∀ A ∈ E, u.1 ≠ A.1)
    {M₁ M₂ : Finset (Finset (Term n))} (_hdisj : Disjoint M₁ M₂)
    {r₁ r₂ : Finset (Term n)} (hr₁ : IsRepair key D_rest r₁) (hr₂ : IsRepair key D_rest r₂)
    (h1 : ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
      (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r₁) ∧
      E.image (fun A => (A.1, A.2.map μ)) ∈ M₁)
    (h2 : ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
      (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r₂) ∧
      E.image (fun A => (A.1, A.2.map μ)) ∈ M₂) :
    ∃ r : Finset (Term n), IsRepair key D_rest r ∧
      ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
        (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r) ∧
        E.image (fun A => (A.1, A.2.map μ)) ∈ M₁ ∪ M₂ := by
  classical
  let Sat (M : Finset (Finset (Term n))) (r : Finset (Term n)) : Prop :=
    ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
      (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r) ∧
      E.image (fun A => (A.1, A.2.map μ)) ∈ M
  suffices ∀ m, ∀ r₁, IsRepair key D_rest r₁ → (r₁ \ r₂).card = m → ¬ Sat M₁ r₁ →
      ∃ r, IsRepair key D_rest r ∧ ¬ Sat (M₁ ∪ M₂) r by
    exact this (r₁ \ r₂).card r₁ hr₁ rfl h1
  intro m
  induction m with
  | zero =>
    intro r₁ hr₁ hcard hnot1
    have hsub : r₁ ⊆ r₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have heq : r₁ = r₂ := by
      apply Finset.Subset.antisymm hsub
      intro u hu
      obtain ⟨v, hvr₁, huv⟩ := (hr₁.2 u (hr₂.1 hu)).exists
      exact (unique_key hr₂ (hsub hvr₁) hu (swap huv)) ▸ hvr₁
    refine ⟨r₁, hr₁, ?_⟩
    rintro ⟨μ, hμK, hμQ, hμM⟩
    rcases Finset.mem_union.mp hμM with hM1 | hM2
    · exact hnot1 ⟨μ, hμK, hμQ, hM1⟩
    · exact h2 ⟨μ, hμK, heq ▸ hμQ, hM2⟩
  | succ m ih =>
    intro r₁ hr₁ hcard hnot1
    by_cases hsat2 : Sat M₂ r₁
    · rcases hsat2 with ⟨μ₂, hμ₂K, hμ₂Q, hμ₂M₂⟩
      -- Some atom `G ∈ Q` has `μ₂(G) ∉ P ∪ r₂`
      have hexG : ∃ G ∈ Q, (G.1, G.2.map μ₂) ∉ P ∪ r₂ := by
        by_contra hall
        push Not at hall
        exact h2 ⟨μ₂, hμ₂K, hall, hμ₂M₂⟩
      obtain ⟨G, hGQ, hGnot⟩ := hexG
      have hGmem : (G.1, G.2.map μ₂) ∈ P ∪ r₁ := hμ₂Q G hGQ
      have hGnE : G ∉ E := by
        intro hGE
        rcases Finset.mem_union.mp hGmem with hP | hr
        · exact hGnot (Finset.mem_union_left _ hP)
        · exact hD_sym _ (hr₁.1 hr) G hGE rfl
      have hG_r1 : (G.1, G.2.map μ₂) ∈ r₁ := by
        rcases Finset.mem_union.mp hGmem with hP | hr
        · exact absurd (Finset.mem_union_left _ hP) hGnot
        · exact hr
      have hG_nr2 : (G.1, G.2.map μ₂) ∉ r₂ := fun hr => hGnot (Finset.mem_union_right _ hr)
      let u₁ := (G.1, G.2.map μ₂)
      obtain ⟨u₂, hu₂r₂, heq12⟩ := (hr₂.2 u₁ (hr₁.1 hG_r1)).exists
      let r₁' := insert u₂ (r₁.erase u₁)
      have hr₁' : IsRepair key D_rest r₁' := repair_swap hr₁ hG_r1 (hr₂.1 hu₂r₂) heq12
      -- Key claim: `¬ Sat M₁ r₁'`!
      have hnot1' : ¬ Sat M₁ r₁' := by
        rintro ⟨μ₁, hμ₁K, hμ₁Q, hμ₁M₁⟩
        -- `μ₁` must use `u₂`, at atom `G` (by self-join-freeness)
        have hμ₁G : (G.1, G.2.map μ₁) = u₂ := by
          by_contra hneG
          apply hnot1
          refine ⟨μ₁, hμ₁K, fun H hHQ => ?_, hμ₁M₁⟩
          rcases Finset.mem_union.mp (hμ₁Q H hHQ) with hP | hr'
          · exact Finset.mem_union_left _ hP
          · rcases Finset.mem_insert.mp hr' with heq | her
            · have hHG : H = G := hsjf H hHQ G hGQ (by
                have h1' := congrArg Prod.fst heq
                exact h1'.trans heq12.1.symm)
              subst hHG
              exact absurd heq hneG
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase her)
        -- Agreement set `A`
        let Ag : Finset ℕ := (queryVars Q ∪ K).filter (fun x => μ₁ x = μ₂ x)
        have hK_Ag : K ⊆ Ag := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx, (hμ₁K x hx).trans (hμ₂K x hx).symm⟩
        have hkeyG_Ag : keyVars key G ⊆ Ag := by
          intro x hx
          have hxQ : x ∈ queryVars Q := Finset.mem_biUnion.mpr
            ⟨G, hGQ, keyVars_subset_atomVars hkey (hwt G hGQ) hx⟩
          have hke : KeyEqual key (G.1, G.2.map μ₁) (G.1, G.2.map μ₂) := by
            rw [hμ₁G]; exact swap heq12
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxQ,
            (keyEqual_map_iff hkey (hwt G hGQ) μ₁ μ₂).mp hke x hx⟩
        have hAg_closed : ∀ H ∈ Q.erase G, keyVars key H ⊆ Ag → atomVars H ⊆ Ag := by
          intro H hHer hHk x hxH
          rcases Finset.mem_erase.mp hHer with ⟨hHG, hHQ⟩
          have hke : KeyEqual key (H.1, H.2.map μ₁) (H.1, H.2.map μ₂) :=
            (keyEqual_map_iff hkey (hwt H hHQ) μ₁ μ₂).mpr (fun y hy => (Finset.mem_filter.mp (hHk hy)).2)
          have hμ_eq : (H.1, H.2.map μ₁) = (H.1, H.2.map μ₂) := by
            by_cases hHE : H ∈ E
            · have h1P : (H.1, H.2.map μ₁) ∈ P := by
                rcases Finset.mem_union.mp (hμ₁Q H hHQ) with hP | hr
                · exact hP
                · exact absurd rfl (hD_sym _ (hr₁'.1 hr) H hHE)
              have h2P : (H.1, H.2.map μ₂) ∈ P := by
                rcases Finset.mem_union.mp (hμ₂Q H hHQ) with hP | hr
                · exact hP
                · exact absurd rfl (hD_sym _ (hr₁.1 hr) H hHE)
              exact unique_key hPcon h1P h2P hke
            · have h1r : (H.1, H.2.map μ₁) ∈ r₁ := by
                rcases Finset.mem_union.mp (hμ₁Q H hHQ) with hP | hr'
                · obtain ⟨A, hAE, hHA⟩ := hP_sym _ hP
                  exact absurd (hsjf H hHQ A (hEQ hAE) hHA ▸ hAE) hHE
                · rcases Finset.mem_insert.mp hr' with heq | her
                  · exact absurd (hsjf H hHQ G hGQ ((congrArg Prod.fst heq).trans heq12.1.symm)) hHG
                  · exact Finset.mem_of_mem_erase her
              have h2r : (H.1, H.2.map μ₂) ∈ r₁ := by
                rcases Finset.mem_union.mp (hμ₂Q H hHQ) with hP | hr
                · obtain ⟨A, hAE, hHA⟩ := hP_sym _ hP
                  exact absurd (hsjf H hHQ A (hEQ hAE) hHA ▸ hAE) hHE
                · exact hr
              exact unique_key hr₁ h1r h2r hke
          have hxQ : x ∈ queryVars Q := Finset.mem_biUnion.mpr ⟨H, hHQ, hxH⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxQ,
            (map_eq_iff_atomVars μ₁ μ₂).mp hμ_eq x hxH⟩
        have hUG_Ag : fdClosure key (Q.erase G) K (keyVars key G) ⊆ Ag :=
          fdClosure_subset_of_closed key (Q.erase G) K (keyVars key G) Ag hK_Ag hkeyG_Ag hAg_closed
        let CE := Q.filter (fun H => ∃ F ∈ E, VarPath Q Ag F H)
        have hE_CE : E ⊆ CE := fun F hFE =>
          Finset.mem_filter.mpr ⟨hEQ hFE, F, hFE, Relation.ReflTransGen.refl⟩
        have hGnCE : G ∉ CE := by
          intro hGCE
          rcases (Finset.mem_filter.mp hGCE).2 with ⟨F, hFE, hpath⟩
          have hGF : Attack key Q K G F :=
            ⟨hGQ, hEQ hFE, fun h => hGnE (h ▸ hFE),
              varPath_mono (Finset.Subset.refl _) hUG_Ag (varPath_symm hpath)⟩
          exact hunatt G (Finset.mem_sdiff.mpr ⟨hGQ, hGnE⟩) F hFE hGF
        let μstar : ℕ → ℕ := fun x => if x ∈ queryVars CE then μ₁ x else μ₂ x
        apply hnot1
        refine ⟨μstar, fun x hx => ?_, fun H hHQ => ?_, ?_⟩
        · dsimp only [μstar]; split_ifs <;> [exact hμ₁K x hx; exact hμ₂K x hx]
        · by_cases hHCE : H ∈ CE
          · have heqH : (H.1, H.2.map μstar) = (H.1, H.2.map μ₁) := by
              rw [map_eq_iff_atomVars]
              intro x hxH
              have hxV : x ∈ queryVars CE := Finset.mem_biUnion.mpr ⟨H, hHCE, hxH⟩
              simp [μstar, hxV]
            rw [heqH]
            rcases Finset.mem_union.mp (hμ₁Q H hHQ) with hP | hr'
            · exact Finset.mem_union_left _ hP
            · rcases Finset.mem_insert.mp hr' with heq | her
              · have hHG : H = G := hsjf H hHQ G hGQ ((congrArg Prod.fst heq).trans heq12.1.symm)
                exact absurd (hHG ▸ hHCE) hGnCE
              · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase her)
          · have heqH : (H.1, H.2.map μstar) = (H.1, H.2.map μ₂) := by
              rw [map_eq_iff_atomVars]
              intro x hxH
              dsimp only [μstar]
              split_ifs with hxV
              · rcases Finset.mem_biUnion.mp hxV with ⟨H', hH'CE, hxH'⟩
                by_contra hneq
                have hxQ : x ∈ queryVars Q := Finset.mem_biUnion.mpr ⟨H, hHQ, hxH⟩
                have hxnAg : x ∉ Ag := fun hxA => hneq (Finset.mem_filter.mp hxA).2
                rcases Finset.mem_filter.mp hH'CE with ⟨hH'Q, F, hFE, hpath⟩
                exact hHCE (Finset.mem_filter.mpr ⟨hHQ, F, hFE,
                  Relation.ReflTransGen.tail hpath ⟨hH'Q, hHQ, x, hxH', hxH, hxnAg⟩⟩)
              · rfl
            rw [heqH]
            exact hμ₂Q H hHQ
        · have heqImg : E.image (fun A => (A.1, A.2.map μstar)) =
              E.image (fun A => (A.1, A.2.map μ₁)) := by
            apply Finset.image_congr
            intro A hAE
            rw [map_eq_iff_atomVars]
            intro x hxA
            have hxV : x ∈ queryVars CE := Finset.mem_biUnion.mpr ⟨A, hE_CE hAE, hxA⟩
            simp [μstar, hxV]
          rw [heqImg]; exact hμ₁M₁
      have hsdiff : r₁' \ r₂ = (r₁ \ r₂).erase u₁ := by
        ext x
        simp only [r₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hxr₁⟩, hxnr₂⟩
          · exact absurd hu₂r₂ hxnr₂
          · exact ⟨hne, hxr₁, hxnr₂⟩
        · rintro ⟨hne, hxr₁, hxnr₂⟩
          exact ⟨Or.inr ⟨hne, hxr₁⟩, hxnr₂⟩
      have hcard' : (r₁' \ r₂).card = m := by
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hG_r1, hG_nr2⟩), hcard]; omega
      exact ih r₁' hr₁' hcard' hnot1'
    · refine ⟨r₁, hr₁, ?_⟩
      rintro ⟨μ, hμK, hμQ, hμM⟩
      rcases Finset.mem_union.mp hμM with hM1 | hM2
      · exact hnot1 ⟨μ, hμK, hμQ, hM1⟩
      · exact hsat2 ⟨μ, hμK, hμQ, hM2⟩

/-- Combining counter-repairs across an entire finite family `M` of `E`-matches. -/
lemma unattacked_combine_finset {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {Q E : Finset (Term n)} (hEQ : E ⊆ Q)
    (hwt : ∀ A ∈ Q, A.2.length = ar A.1)
    (hsjf : ∀ A ∈ Q, ∀ B ∈ Q, A.1 = B.1 → A = B)
    {K : Finset ℕ} {α : ℕ → ℕ}
    (hunatt : ∀ G ∈ Q \ E, ∀ F ∈ E, ¬ Attack key Q K G F)
    {P D_rest : Finset (Term n)}
    (hPcon : IsRepair key P P)
    (hP_sym : ∀ u ∈ P, ∃ A ∈ E, u.1 = A.1)
    (hD_sym : ∀ u ∈ D_rest, ∀ A ∈ E, u.1 ≠ A.1)
    (M : Finset (Finset (Term n)))
    (hM : ∀ s ∈ M, ∃ r, IsRepair key D_rest r ∧
      ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
        (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r) ∧
        E.image (fun A => (A.1, A.2.map μ)) = s) :
    ∃ r : Finset (Term n), IsRepair key D_rest r ∧
      ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
        (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r) ∧
        E.image (fun A => (A.1, A.2.map μ)) ∈ M := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    obtain ⟨r, hr⟩ := has_repair key D_rest
    exact ⟨r, hr, by simp⟩
  | @insert s M hs ih =>
    obtain ⟨r₁, hr₁, hnot₁⟩ := ih (fun t ht => hM t (Finset.mem_insert_of_mem ht))
    obtain ⟨r₂, hr₂, hnot₂⟩ := hM s (Finset.mem_insert_self _ _)
    have hnot₂' : ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
        (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P ∪ r₂) ∧
        E.image (fun A => (A.1, A.2.map μ)) ∈ ({s} : Finset _) := by
      simpa using hnot₂
    have hdisj : Disjoint M {s} := Finset.disjoint_singleton_right.mpr hs
    obtain ⟨r, hr, hnot⟩ := unattacked_combine hkey hEQ hwt hsjf hunatt hPcon hP_sym hD_sym
      hdisj hr₁ hr₂ hnot₁ hnot₂'
    refine ⟨r, hr, ?_⟩
    simpa only [Finset.union_singleton] using hnot

/-- Unique-Block Forcing Lemma for `Q \ E`:
If `CertainFixed key (Q \ E) (K ∪ queryVars I_bot) θ_S D_rest` holds and
`keyVars B ⊆ fdClosure key (Q \ E) (K ∪ queryVars I_bot) ∅` (where `keyVars I_bot ⊆ V_C`),
then EVERY repair of `D_rest` forces the EXACT SAME `keyVars B` values! -/
lemma unique_block_forcing {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {Q E : Finset (Term n)} (hEQ : E ⊆ Q)
    (hwt : ∀ A ∈ Q, A.2.length = ar A.1)
    (hsjf : ∀ A ∈ Q, ∀ B ∈ Q, A.1 = B.1 → A = B)
    {K : Finset ℕ}
    (hEcl : ∀ A ∈ E, ∀ B ∈ E, fdClosure key Q K (keyVars key A) = fdClosure key Q K (keyVars key B))
    (hunatt : ∀ G ∈ Q \ E, ∀ F ∈ E, ¬ Attack key Q K G F)
    (hnoE : ∀ G ∈ Q \ E, ∀ A ∈ E, keyVars key G ⊆ fdClosure key Q K (keyVars key A) →
      ∀ F ∈ E, ¬ (keyVars key F ⊆ fdClosure key ((Q \ E).erase G) K (keyVars key G)))
    {I_bot : Finset (Term n)} (hIbotE : I_bot ⊆ E) (hIbotNe : I_bot.Nonempty)
    {B : Term n} (hBE : B ∈ E)
    (hBdet : keyVars key B ⊆ fdClosure key (Q \ E) (K ∪ queryVars I_bot) ∅)
    {θ_S : ℕ → ℕ} {D_rest : Finset (Term n)}
    (hcert : CertainFixed key (Q \ E) (K ∪ queryVars I_bot) θ_S D_rest) :
    ∃ k_val : ℕ → ℕ,
      ∀ r, IsRepair key D_rest r →
        ∀ μ : ℕ → ℕ, (∀ x ∈ K ∪ queryVars I_bot, μ x = θ_S x) →
          (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r) →
          ∀ x ∈ keyVars key B, μ x = k_val x := by
  classical
  obtain ⟨r₀, hr₀⟩ := has_repair key D_rest
  obtain ⟨μ₀, hμ₀K, hμ₀Q⟩ := hcert r₀ hr₀
  refine ⟨μ₀, ?_⟩
  -- First, within ANY single repair `r`, two matches agree on `fdClosure (Q \ E) (K ∪ queryVars I_bot) ∅`
  have hsame_in_repair : ∀ r, IsRepair key D_rest r →
      ∀ μ₁ μ₂ : ℕ → ℕ,
        (∀ x ∈ K ∪ queryVars I_bot, μ₁ x = θ_S x) →
        (∀ x ∈ K ∪ queryVars I_bot, μ₂ x = θ_S x) →
        (∀ H ∈ Q \ E, (H.1, H.2.map μ₁) ∈ r) →
        (∀ H ∈ Q \ E, (H.1, H.2.map μ₂) ∈ r) →
        ∀ x ∈ fdClosure key (Q \ E) (K ∪ queryVars I_bot) ∅, μ₁ x = μ₂ x := by
    intro r hr μ₁ μ₂ h1K h2K h1Q h2Q
    apply fdClosure_ind key (Q \ E) (K ∪ queryVars I_bot) ∅ (fun x => μ₁ x = μ₂ x)
    · intro x hx; exact (h1K x hx).trans (h2K x hx).symm
    · intro x hx; simp at hx
    · intro H hH hk
      have hHQ : H ∈ Q := Finset.sdiff_subset hH
      have hke : KeyEqual key (H.1, H.2.map μ₁) (H.1, H.2.map μ₂) :=
        (keyEqual_map_iff hkey (hwt H hHQ) μ₁ μ₂).mpr hk
      have heq := unique_key hr (h1Q H hH) (h2Q H hH) hke
      exact (map_eq_iff_atomVars μ₁ μ₂).mp heq
  -- Now suppose some repair `r₁` has a match `μ₁` disagreeing with `μ₀` on `keyVars B`
  intro r₁ hr₁ μ₁ hμ₁K hμ₁Q x hxB
  by_contra hneq
  let P (r : Finset (Term n)) : Prop :=
    ∃ μ : ℕ → ℕ, (∀ y ∈ K ∪ queryVars I_bot, μ y = θ_S y) ∧
      (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r) ∧ μ x = μ₀ x
  have hP0 : P r₀ := ⟨μ₀, hμ₀K, hμ₀Q, rfl⟩
  have hnP1 : ¬ P r₁ := by
    rintro ⟨μ', hμ'K, hμ'Q, hμ'x⟩
    have heq := hsame_in_repair r₁ hr₁ μ₁ μ' hμ₁K hμ'K hμ₁Q hμ'Q x (hBdet hxB)
    exact hneq (heq.trans hμ'x)
  obtain ⟨r, u₁, hu₁r, u₂, hu₂D, hr, heq12, hne12, hPr, hnPr'⟩ :=
    exists_adjacent_repair_flip P hr₀ hr₁ hP0 hnP1
  let r' := insert u₂ (r.erase u₁)
  have hr' : IsRepair key D_rest r' := repair_swap hr hu₁r hu₂D heq12
  obtain ⟨μa, hμaK, hμaQ, hμax⟩ := hPr
  obtain ⟨μb, hμbK, hμbQ⟩ := hcert r' hr'
  have hμab_neq : μa x ≠ μb x := by
    intro heq
    exact hnPr' ⟨μb, hμbK, hμbQ, heq.symm.trans hμax⟩
  -- `μa` must use `u₁` at some atom `G ∈ Q \ E`
  have hexG : ∃ G ∈ Q \ E, (G.1, G.2.map μa) = u₁ := by
    by_contra hall
    push Not at hall
    have hμa_in_r' : ∀ H ∈ Q \ E, (H.1, H.2.map μa) ∈ r' := fun H hH =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hall H hH, hμaQ H hH⟩)
    exact hμab_neq (hsame_in_repair r' hr' μa μb hμaK hμbK hμa_in_r' hμbQ x (hBdet hxB))
  obtain ⟨G, hG, hμaG⟩ := hexG
  have hGQ : G ∈ Q := Finset.sdiff_subset hG
  -- Show `μa` and `μb` agree on `Y := fdClosure ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅`
  let Y := fdClosure key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅
  have hAgreeY : ∀ y ∈ Y, μa y = μb y := by
    apply fdClosure_ind key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅ (fun y => μa y = μb y)
    · intro y hy; exact (hμaK y hy).trans (hμbK y hy).symm
    · intro y hy; simp at hy
    · intro H hHer hk
      rcases Finset.mem_erase.mp hHer with ⟨hHG, hH⟩
      have hHQ : H ∈ Q := Finset.sdiff_subset hH
      have h1r : (H.1, H.2.map μa) ∈ r := hμaQ H hH
      have h2r : (H.1, H.2.map μb) ∈ r := by
        rcases Finset.mem_insert.mp (hμbQ H hH) with heq | her
        · have hsym : H.1 = G.1 := (congrArg Prod.fst heq).trans
            (heq12.1.symm.trans (congrArg Prod.fst hμaG).symm)
          exact absurd (hsjf H hHQ G hGQ hsym) hHG
        · exact Finset.mem_of_mem_erase her
      have hke : KeyEqual key (H.1, H.2.map μa) (H.1, H.2.map μb) :=
        (keyEqual_map_iff hkey (hwt H hHQ) μa μb).mpr hk
      exact (map_eq_iff_atomVars μa μb).mp (unique_key hr h1r h2r hke)
  have hxnY : x ∉ Y := fun hxY => hμab_neq (hAgreeY x hxY)
  have hkeyG_Y : keyVars key G ⊆ Y := by
    by_contra hGnY
    have hZeqY : fdClosure key (Q \ E) (K ∪ queryVars I_bot) ∅ ⊆ Y := by
      apply fdClosure_subset_of_closed key (Q \ E) (K ∪ queryVars I_bot) ∅ Y
        (subset_fdClosure_left key _ _ _) (Finset.empty_subset _)
      intro H hH hHk
      by_cases hHG : H = G
      · subst hHG; exact absurd hHk hGnY
      · exact fdClosure_closed key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅
          (Finset.mem_erase.mpr ⟨hHG, hH⟩) hHk
    exact hxnY (hZeqY (hBdet hxB))
  -- Show `Y ⊆ V_C = fdClosure key Q K (keyVars A₀)` for `A₀ ∈ I_bot ⊆ E`
  obtain ⟨A₀, hA₀I⟩ := hIbotNe
  have hA₀E : A₀ ∈ E := hIbotE hA₀I
  have hIbotSubVC : queryVars I_bot ⊆ fdClosure key Q K (keyVars key A₀) := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨A, hAI, hyA⟩
    have hAE : A ∈ E := hIbotE hAI
    rw [hEcl A₀ hA₀E A hAE]
    exact fdClosure_closed key Q K (keyVars key A) (hEQ hAE)
      (subset_fdClosure_right key Q K (keyVars key A)) hyA
  have hYsubVC : Y ⊆ fdClosure key Q K (keyVars key A₀) := by
    apply fdClosure_subset_of_closed key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅ _
      (Finset.union_subset (subset_fdClosure_left key Q K _) hIbotSubVC)
      (Finset.empty_subset _)
    intro H hH hHk
    exact fdClosure_closed key Q K (keyVars key A₀)
      (Finset.sdiff_subset (Finset.mem_of_mem_erase hH)) hHk
  -- Therefore `U(G) = fdClosure (Q.erase G) K (keyVars G) ⊆ Y`!
  have hUGsubY : fdClosure key (Q.erase G) K (keyVars key G) ⊆ Y := by
    have hUeq : fdClosure key (Q.erase G) K (keyVars key G) ⊆
        fdClosure key ((Q \ E).erase G) K (keyVars key G) := by
      apply fdClosure_subset_of_closed key (Q.erase G) K (keyVars key G) _
        (subset_fdClosure_left key _ K _) (subset_fdClosure_right key _ K _)
      intro H hH hHk
      rcases Finset.mem_erase.mp hH with ⟨hHG, hHQ⟩
      by_cases hHE : H ∈ E
      · exact absurd hHk (hnoE G hG A₀ hA₀E (hkeyG_Y.trans hYsubVC) H hHE)
      · exact fdClosure_closed key ((Q \ E).erase G) K (keyVars key G)
          (Finset.mem_erase.mpr ⟨hHG, Finset.mem_sdiff.mpr ⟨hHQ, hHE⟩⟩) hHk
    refine hUeq.trans ?_
    apply fdClosure_subset_of_closed key ((Q \ E).erase G) K (keyVars key G) Y
      (Finset.subset_union_left.trans (subset_fdClosure_left key _ _ _))
      hkeyG_Y
      (fun H hH hHk => fdClosure_closed key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅ hH hHk)
  -- Now apply FD-Closure Path Lemma on `(Q \ E).erase G` starting from `Y ∪ atomVars G` to reach `x ∈ keyVars B \ Y`!
  have hx_from_G : x ∈ fdClosure key ((Q \ E).erase G) Y (atomVars G) := by
    have hsub : fdClosure key (Q \ E) (K ∪ queryVars I_bot) ∅ ⊆
        fdClosure key ((Q \ E).erase G) Y (atomVars G) := by
      apply fdClosure_subset_of_closed key (Q \ E) (K ∪ queryVars I_bot) ∅ _
        ((subset_fdClosure_left key _ _ _).trans (subset_fdClosure_left key _ Y _))
        (Finset.empty_subset _)
      intro H hH hHk
      by_cases hHG : H = G
      · subst hHG; exact subset_fdClosure_right key _ Y _
      · exact fdClosure_closed key ((Q \ E).erase G) Y (atomVars G)
          (Finset.mem_erase.mpr ⟨hHG, hH⟩) hHk
    exact hsub (hBdet hxB)
  have hpathRes := fdClosure_varPath_outside key ((Q \ E).erase G) Y (atomVars G) Y
    (Finset.Subset.refl _)
    (fun H hH hHk => fdClosure_closed key ((Q \ E).erase G) (K ∪ queryVars I_bot) ∅ hH hHk)
    (fun H hH => keyVars_subset_atomVars hkey (hwt H (Finset.sdiff_subset (Finset.mem_of_mem_erase hH))))
    x hx_from_G hxnY
  have hxBatom : x ∈ atomVars B := keyVars_subset_atomVars hkey (hwt B (hEQ hBE)) hxB
  have hGB : Attack key Q K G B := by
    refine ⟨hGQ, hEQ hBE, fun heq => (Finset.mem_sdiff.mp hG).2 (heq ▸ hBE), ?_⟩
    rcases hpathRes with hxG | ⟨A₁, hA₁, A₂, hA₂, ⟨y, hyG, hyA₁, hynY⟩, hxA₂, hpath⟩
    · exact Relation.ReflTransGen.single ⟨hGQ, hEQ hBE, x, hxG, hxBatom, fun h => hxnY (hUGsubY h)⟩
    · have hA₁Q : A₁ ∈ Q := Finset.sdiff_subset (Finset.mem_of_mem_erase hA₁)
      have hA₂Q : A₂ ∈ Q := Finset.sdiff_subset (Finset.mem_of_mem_erase hA₂)
      have hstep1 : VarPath Q (fdClosure key (Q.erase G) K (keyVars key G)) G A₁ :=
        Relation.ReflTransGen.single ⟨hGQ, hA₁Q, y, hyG, hyA₁, fun h => hynY (hUGsubY h)⟩
      have hstep2 : VarPath Q (fdClosure key (Q.erase G) K (keyVars key G)) A₁ A₂ :=
        varPath_mono ((Finset.erase_subset _ _).trans Finset.sdiff_subset) hUGsubY hpath
      have hstep3 : VarPath Q (fdClosure key (Q.erase G) K (keyVars key G)) A₂ B :=
        Relation.ReflTransGen.single ⟨hA₂Q, hEQ hBE, x, hxA₂, hxBatom, fun h => hxnY (hUGsubY h)⟩
      exact (hstep1.trans hstep2).trans hstep3
  exact hunatt G hG B hBE hGB

/-- Matching a single fact `v` against `(B, K, α)` yields a valuation `θ_v` agreeing with `α` on `K`. -/
lemma exists_val_of_atom_match {B : Term n} {K : Finset ℕ} {α : ℕ → ℕ} {v : Term n}
    (h : ∃ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) ∧ (B.1, B.2.map θ) = v) :
    ∃ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) ∧ (B.1, B.2.map θ) = v := h

/-- Theorem 1 (Figueira-Padmanabha-Segoufin-Sirangelo LMCS 2025 Theorem 4.4):
If a self-join-free query `(Q, K)` has no strong cycle and `D` admits a winning Duplicator
strategy of width `|Q|`, then `¬ CertainFixed key Q K α D`. -/
theorem no_strong_cycle_counter_repair {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R) :
    ∀ m : ℕ, ∀ (Q : Finset (Term n)), Q.card ≤ m →
      (∀ A ∈ Q, A.2.length = ar A.1) →
      (∀ A ∈ Q, ∀ B ∈ Q, A.1 = B.1 → A = B) →
      ∀ (K : Finset ℕ) (α : ℕ → ℕ) (D : Finset (Term n)),
        (∀ u ∈ D, u.2.length = ar u.1) →
        ¬ HasStrongCycle key Q K →
        (∃ L, WinStrat key Q K α D L) →
        ¬ CertainFixed key Q K α D := by
  classical
  intro m
  induction m with
  | zero =>
    intro Q hQcard _ _ K α D _ _ ⟨L, hL⟩ _
    have hQempty : Q = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQcard)
    subst hQempty
    have hnosat := (hL.2 ∅ hL.1 (Finset.empty_subset _) le_rfl).1
    exact hnosat ⟨α, fun _ _ => rfl, by simp⟩
  | succ m ih =>
    intro Q hQcard hwt hsjf K α D hDwt hno ⟨L₀, hL₀⟩ hcert
    by_cases hQempty : Q = ∅
    · subst hQempty
      have hnosat := (hL₀.2 ∅ hL₀.1 (Finset.empty_subset _) le_rfl).1
      exact hnosat ⟨α, fun _ _ => rfl, by simp⟩
    obtain ⟨L, hL, hLdown⟩ := winStrat_downward hL₀
    have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQempty
    obtain ⟨E, hEQ, hEne, hEcl, hunatt, hnoE⟩ :=
      exists_unattacked_keyEquiv_class hkey hwt hno hQne
    -- Split `D` into `D_E` (relations in `E`) and `D_rest` (relations outside `E`)
    let D_E := D.filter (fun u => ∃ A ∈ E, u.1 = A.1)
    let D_rest := D.filter (fun u => ¬ ∃ A ∈ E, u.1 = A.1)
    have hDEsub : D_E ⊆ D := Finset.filter_subset _ _
    have hDRsub : D_rest ⊆ D := Finset.filter_subset _ _
    have hDE_sym : ∀ u ∈ D_E, ∃ A ∈ E, u.1 = A.1 := fun u hu => (Finset.mem_filter.mp hu).2
    have hDR_sym : ∀ u ∈ D_rest, ∀ A ∈ E, u.1 ≠ A.1 := fun u hu A hAE => by
      have h := (Finset.mem_filter.mp hu).2
      exact fun heq => h ⟨A, hAE, heq⟩
    have hDE_closed : ∀ u ∈ D_E, ∀ v ∈ D, KeyEqual key u v → v ∈ D_E := by
      intro u hu v hv huv
      obtain ⟨A, hAE, huA⟩ := hDE_sym u hu
      exact Finset.mem_filter.mpr ⟨hv, A, hAE, huv.1.symm.trans huA⟩
    have hDR_closed : ∀ u ∈ D_rest, ∀ v ∈ D, KeyEqual key u v → v ∈ D_rest := by
      intro u hu v hv huv
      refine Finset.mem_filter.mpr ⟨hv, ?_⟩
      rintro ⟨A, hAE, hvA⟩
      exact hDR_sym u hu A hAE (huv.1.trans hvA)
    -- Helper: given a full `E`-match `S` (`S = E.image (fun A => (A.1, A.2.map θ))`) with `L S`,
    -- IH on `Q \ E` yields `¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest`!
    have hIH_E : ∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
        (∀ A ∈ E, (A.1, A.2.map θ) ∈ D_E) →
        L (E.image (fun A => (A.1, A.2.map θ))) →
        ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest := by
      intro θ hθK hθD hLS
      let S := E.image (fun A => (A.1, A.2.map θ))
      have hSD : S ⊆ D := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨A, hAE, rfl⟩
        exact hDEsub (hθD A hAE)
      have hScard : S.card ≤ E.card := Finset.card_image_le
      have hQsplit : (Q \ E).card + E.card = Q.card := Finset.card_sdiff_add_card_eq_card hEQ
      have hQEcard : (Q \ E).card ≤ m := by
        have hEpos : 1 ≤ E.card := Finset.one_le_card.mpr hEne
        omega
      have hnoQE : ¬ HasStrongCycle key (Q \ E) (K ∪ queryVars E) :=
        noStrongCycle_mono_freeze Finset.sdiff_subset Finset.subset_union_left
          (fun A hA => by
            have hAE : A ∈ E := by
              rcases Finset.mem_sdiff.mp hA with ⟨hAQ, hAn⟩
              by_contra hAnE; exact hAn (Finset.mem_sdiff.mpr ⟨hAQ, hAnE⟩)
            exact (Finset.subset_biUnion_of_mem atomVars hAE).trans Finset.subset_union_right)
          hno
      apply ih (Q \ E) hQEcard (fun A hA => hwt A (Finset.sdiff_subset hA))
        (fun A hA B hB => hsjf A (Finset.sdiff_subset hA) B (Finset.sdiff_subset hB))
        (K ∪ queryVars E) θ D_rest (fun u hu => hDwt u (hDRsub hu)) hnoQE
      refine ⟨fun X => L (S ∪ X), by simpa [S] using hLS, ?_⟩
      intro X hLX hXD hXcard
      have hSX_D : S ∪ X ⊆ D := Finset.union_subset hSD (hXD.trans hDRsub)
      have hSX_card : (S ∪ X).card ≤ Q.card :=
        (Finset.card_union_le S X).trans (by omega)
      obtain ⟨hnosat, hresp⟩ := hL.2 (S ∪ X) hLX hSX_D hSX_card
      refine ⟨?_, ?_⟩
      · rintro ⟨μ, hμK, hμQE⟩
        apply hnosat
        refine ⟨μ, fun x hx => (hμK x (Finset.mem_union_left _ hx)).trans (hθK x hx), fun A hAQ => ?_⟩
        by_cases hAE : A ∈ E
        · have heqA : (A.1, A.2.map μ) = (A.1, A.2.map θ) := by
            rw [map_eq_iff_atomVars]
            intro x hxA
            exact hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hAE, hxA⟩))
          rw [heqA]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hAE)
        · exact Finset.mem_union_right _ (hμQE A (Finset.mem_sdiff.mpr ⟨hAQ, hAE⟩))
      · intro u hu
        obtain ⟨v, hvD, huv, hstay⟩ := hresp u (hDRsub hu)
        refine ⟨v, hDR_closed u hu v hvD huv, huv, fun T hT hTcard => ?_⟩
        have hsub : S ∪ T ⊆ insert v (S ∪ X) := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwS | hwT
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hwS)
          · rcases Finset.mem_insert.mp (hT hwT) with rfl | hwX
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hwX)
        exact hstay (S ∪ T) hsub ((Finset.card_union_le S T).trans (by omega))
    -- Define `blocksOf P` and `avail P` on `D_E`, and `SafeClosedExt P`
    let blocksOf (P : Finset (Term n)) : Finset (Term n) :=
      D_E.filter (fun u => ∃ p ∈ P, KeyEqual key u p)
    let avail (P : Finset (Term n)) : Finset (Term n) :=
      P ∪ (D_E \ blocksOf P)
    let SafeClosedExt (P : Finset (Term n)) : Prop :=
      P ⊆ D_E ∧ IsRepair key P P ∧
      ∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
        (∀ A ∈ E, (A.1, A.2.map θ) ∈ avail P) →
        (∃ A ∈ E, (A.1, A.2.map θ) ∈ P) →
        ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest
    -- Key Unbranching Walk Step: if `SafeClosedExt P` and `D_E \ blocksOf P` is nonempty,
    -- extend `P` to `P'` with `SafeClosedExt P'` and strictly fewer uncovered facts in `D_E \ blocksOf P'`!
    have hWalkExtend : ∀ P : Finset (Term n), SafeClosedExt P → (D_E \ blocksOf P).Nonempty →
        ∃ P', SafeClosedExt P' ∧ (D_E \ blocksOf P').card < (D_E \ blocksOf P).card := by
      intro P ⟨hPsub, hPcon, hPsafe⟩ hremNe
      let D' := D_E \ blocksOf P
      have hD'sub : D' ⊆ D_E := Finset.sdiff_subset
      have hD'closed : ∀ u ∈ D', ∀ v ∈ D, KeyEqual key u v → v ∈ D' := by
        intro u hu v hv huv
        rcases Finset.mem_sdiff.mp hu with ⟨huE, hunB⟩
        refine Finset.mem_sdiff.mpr ⟨hDE_closed u huE v hv huv, ?_⟩
        intro hvB
        rcases Finset.mem_filter.mp hvB with ⟨_, p, hpP, hvp⟩
        exact hunB (Finset.mem_filter.mpr ⟨huE, p, hpP, chain huv hvp⟩)
      -- Pick a starting fact `u₀ ∈ D'` with `L {u₀}`
      obtain ⟨w₀, hw₀⟩ := hremNe
      obtain ⟨u₀, hu₀D, hw₀u₀, hstay₀⟩ := (hL.2 ∅ hL.1 (Finset.empty_subset _) (Nat.zero_le _)).2 w₀ (hDEsub (hD'sub hw₀))
      have hu₀D' : u₀ ∈ D' := hD'closed w₀ hw₀ u₀ hu₀D hw₀u₀
      have hLu₀ : L {u₀} := hstay₀ {u₀} (Finset.Subset.refl _) (by
        have hQpos : 1 ≤ Q.card := Finset.one_le_card.mpr hQne
        simpa using hQpos)
      obtain ⟨A₀, hA₀E, hu₀A₀⟩ := hDE_sym u₀ (hD'sub hu₀D')
      -- Helper: if `u₀` doesn't even match `(A₀, K, α)`, then `P ∪ {u₀}` works immediately!
      by_cases hmatch₀ : ∃ θ₀ : ℕ → ℕ, (∀ x ∈ K, θ₀ x = α x) ∧ (A₀.1, A₀.2.map θ₀) = u₀
      swap
      · let P' := insert u₀ P
        have hu₀nB : u₀ ∉ blocksOf P := (Finset.mem_sdiff.mp hu₀D').2
        have hP'con : IsRepair key P' P' := by
          rw [consistent]
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hxP <;>
            rcases Finset.mem_insert.mp hy with rfl | hyP
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨hD'sub hu₀D', y, hyP, hxy⟩) hu₀nB
          · exact absurd (Finset.mem_filter.mpr ⟨hD'sub hu₀D', x, hxP, swap hxy⟩) hu₀nB
          · exact unique_key hPcon hxP hyP hxy
        have hP'sub : P' ⊆ D_E := Finset.insert_subset (hD'sub hu₀D') hPsub
        have hBsub : blocksOf P ⊆ blocksOf P' := fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hxE, p, hpP, hxp⟩
          exact Finset.mem_filter.mpr ⟨hxE, p, Finset.mem_insert_of_mem hpP, hxp⟩
        have hAvSub : avail P' ⊆ avail P := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxP' | hxs
          · rcases Finset.mem_insert.mp hxP' with rfl | hxP
            · exact Finset.mem_union_right _ hu₀D'
            · exact Finset.mem_union_left _ hxP
          · exact Finset.mem_union_right _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBsub hxs)
        refine ⟨P', ⟨hP'sub, hP'con, ?_⟩, ?_⟩
        · intro θ hθK hθAv ⟨A, hAE, hAP'⟩
          rcases Finset.mem_insert.mp hAP' with hAu₀ | hAP
          · have hAA₀ : A = A₀ := hsjf A (hEQ hAE) A₀ (hEQ hA₀E) ((congrArg Prod.fst hAu₀).trans hu₀A₀)
            subst hAA₀
            exact absurd ⟨θ, hθK, hAu₀⟩ hmatch₀
          · exact hPsafe θ hθK (fun B hBE => hAvSub (hθAv B hBE)) ⟨A, hAE, hAP⟩
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBsub, fun heq => ?_⟩
          have hu₀in : u₀ ∈ D_E \ blocksOf P' := heq.symm ▸ hu₀D'
          exact (Finset.mem_sdiff.mp hu₀in).2
            (Finset.mem_filter.mpr ⟨hD'sub hu₀D', u₀, Finset.mem_insert_self _ _, same key u₀⟩)
      -- Now `u₀` matches `(A₀, K, α)` via `θ₀`: run the unbranching walk!
      obtain ⟨θ₀, hθ₀K, hθ₀u₀⟩ := hmatch₀
      -- Auxiliary consistency & avail-monotonicity lemmas for `P ∪ W`
      have hPW_con : ∀ W : Finset (Term n), W ⊆ D' → IsRepair key W W →
          IsRepair key (P ∪ W) (P ∪ W) := by
        intro W hWD' hWcon
        rw [consistent]
        intro x hx y hy hxy
        rcases Finset.mem_union.mp hx with hxP | hxW <;>
          rcases Finset.mem_union.mp hy with hyP | hyW
        · exact unique_key hPcon hxP hyP hxy
        · exfalso
          exact (Finset.mem_sdiff.mp (hWD' hyW)).2
            (Finset.mem_filter.mpr ⟨hD'sub (hWD' hyW), x, hxP, swap hxy⟩)
        · exfalso
          exact (Finset.mem_sdiff.mp (hWD' hxW)).2
            (Finset.mem_filter.mpr ⟨hD'sub (hWD' hxW), y, hyP, hxy⟩)
        · exact unique_key hWcon hxW hyW hxy
      have hAv_mono : ∀ W₁ W₂ : Finset (Term n), W₁ ⊆ W₂ → W₂ ⊆ D' →
          IsRepair key W₂ W₂ → avail (P ∪ W₂) ⊆ avail (P ∪ W₁) := by
        intro W₁ W₂ h12 hW₂D' hW₂con x hx
        have hB12 : blocksOf (P ∪ W₁) ⊆ blocksOf (P ∪ W₂) := fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨huE, p, hp, hup⟩
          exact Finset.mem_filter.mpr ⟨huE, p, Finset.union_subset_union_right h12 hp, hup⟩
        rcases Finset.mem_union.mp hx with hxPW₂ | hxs
        · rcases Finset.mem_union.mp hxPW₂ with hxP | hxW₂
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxP)
          · by_cases hxW₁ : x ∈ W₁
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxW₁)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD'sub (hW₂D' hxW₂), ?_⟩)
              intro hxB
              rcases Finset.mem_filter.mp hxB with ⟨_, p, hp, hxp⟩
              rcases Finset.mem_union.mp hp with hpP | hpW₁
              · exact (Finset.mem_sdiff.mp (hW₂D' hxW₂)).2
                  (Finset.mem_filter.mpr ⟨hD'sub (hW₂D' hxW₂), p, hpP, hxp⟩)
              · exact hxW₁ ((unique_key hW₂con hxW₂ (h12 hpW₁) hxp) ▸ hpW₁)
        · exact Finset.mem_union_right _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hB12 hxs)
      have hAv_unique : ∀ W : Finset (Term n), W ⊆ D' → IsRepair key W W →
          ∀ u ∈ P ∪ W, ∀ v ∈ avail (P ∪ W), KeyEqual key u v → u = v := by
        intro W hWD' hWcon u hu v hv huv
        rcases Finset.mem_union.mp hv with hvPW | hvs
        · exact unique_key (hPW_con W hWD' hWcon) hu hvPW huv
        · exfalso
          exact (Finset.mem_sdiff.mp hvs).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvs).1, u, hu, swap huv⟩)
      -- Strong induction on the single Nat measure:
      -- `(D' \ blocksOf W).card * (E.card + 1) * (E.card + 1) + I.card * (E.card + 1) + (E \ I_scc).card`
      have hWalkRec : ∀ meas : ℕ,
          ∀ (W I I_scc : Finset (Term n)) (θ_S : ℕ → ℕ) (A_bot : Term n),
            (D' \ blocksOf W).card * (E.card + 1) * (E.card + 1) +
              I.card * (E.card + 1) + (E \ I_scc).card ≤ meas →
            W ⊆ D' → W.Nonempty → IsRepair key W W →
            I ⊆ E → I_scc ⊆ I → A_bot ∈ I_scc →
            (∀ x ∈ K, θ_S x = α x) →
            (∀ A ∈ I, (A.1, A.2.map θ_S) ∈ W) →
            L (I.image (fun A => (A.1, A.2.map θ_S))) →
            (∀ r_rest, IsRepair key D_rest r_rest →
              ∀ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) →
                (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r_rest) →
                (∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W)) →
                (∀ A ∈ I, (A.1, A.2.map μ) = (A.1, A.2.map θ_S) →
                  (A_bot.1, A_bot.2.map μ) = (A_bot.1, A_bot.2.map θ_S)) ∧
                ((A_bot.1, A_bot.2.map μ) = (A_bot.1, A_bot.2.map θ_S) →
                  ∀ A ∈ I_scc, (A.1, A.2.map μ) = (A.1, A.2.map θ_S))) →
            (∀ w ∈ W \ I.image (fun A => (A.1, A.2.map θ_S)),
              ∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
                (∀ A ∈ E, (A.1, A.2.map θ) ∈ avail (P ∪ W)) →
                (∃ A ∈ E, (A.1, A.2.map θ) = w) →
                ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest) →
            ∃ W_fin : Finset (Term n), W ⊆ W_fin ∧ W_fin ⊆ D' ∧ IsRepair key W_fin W_fin ∧
              SafeClosedExt (P ∪ W_fin) := by
        intro meas
        induction meas using Nat.strong_induction_on with
        | _ meas ihM =>
          intro W I I_scc θ_S A_bot hmeas hWD' hWne hWcon hIE hSccI hAbotScc hθK hIW hLS hForce hDead
          let S := I.image (fun A => (A.1, A.2.map θ_S))
          have hPW_sub : P ∪ W ⊆ D_E := Finset.union_subset hPsub (hWD'.trans hD'sub)
          have hPW_c : IsRepair key (P ∪ W) (P ∪ W) := hPW_con W hWD' hWcon
          have hAvPW_subP : avail (P ∪ W) ⊆ avail P := by
            simpa only [Finset.union_empty] using hAv_mono ∅ W (Finset.empty_subset _) hWD' hWcon
          -- Helper: if every `A ∈ I` is `DeadExt`, then `SafeClosedExt (P ∪ W)` holds immediately!
          have hAllDeadFinish :
              (∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
                (∀ A ∈ E, (A.1, A.2.map θ) ∈ avail (P ∪ W)) →
                (∃ A ∈ I, (A.1, A.2.map θ) = (A.1, A.2.map θ_S)) →
                ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest) →
              ∃ W_fin : Finset (Term n), W ⊆ W_fin ∧ W_fin ⊆ D' ∧ IsRepair key W_fin W_fin ∧
                SafeClosedExt (P ∪ W_fin) := by
            intro hIdead
            refine ⟨W, Finset.Subset.refl _, hWD', hWcon, hPW_sub, hPW_c, ?_⟩
            intro θ hθK' hθAv ⟨A, hAE, hAPW⟩
            rcases Finset.mem_union.mp hAPW with hAP | hAW
            · exact hPsafe θ hθK' (fun H hHE => hAvPW_subP (hθAv H hHE)) ⟨A, hAE, hAP⟩
            · by_cases hAS : (A.1, A.2.map θ) ∈ S
              · rcases Finset.mem_image.mp hAS with ⟨A', hA'I, heqA'⟩
                have hAA' : A = A' := hsjf A (hEQ hAE) A' (hEQ (hIE hA'I)) (congrArg Prod.fst heqA').symm
                subst hAA'
                exact hIdead θ hθK' hθAv ⟨A, hA'I, heqA'.symm⟩
              · exact hDead _ (Finset.mem_sdiff.mpr ⟨hAW, hAS⟩) θ hθK' hθAv ⟨A, hAE, rfl⟩
          -- Case 1: `I_scc = E`!
          by_cases hSccFull : I_scc = E
          · apply hAllDeadFinish
            intro θ hθK' hθAv ⟨A, hAI, hAeq⟩ hcertθ
            have hIeqE : I = E := Finset.Subset.antisymm hIE (hSccFull ▸ hSccI)
            have hLS_E : L (E.image (fun A => (A.1, A.2.map θ_S))) := by
              rwa [← hIeqE]
            apply hIH_E θ_S hθK (fun H hHE => hD'sub (hWD' (hIW H (hIeqE.symm ▸ hHE)))) hLS_E
            intro r_rest hr_rest
            obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
            have hμK0 : ∀ x ∈ K, μ x = α x := fun x hx =>
              (hμK x (Finset.mem_union_left _ hx)).trans (hθK' x hx)
            have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
              (map_eq_iff_atomVars μ θ).mpr (fun x hxH =>
                hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hxH⟩)))
            have hμAv : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W) := fun H hHE =>
              (hμE_eq_θ H hHE).symm ▸ hθAv H hHE
            have hF := hForce r_rest hr_rest μ hμK0 hμQE hμAv
            have hμAbot : (A_bot.1, A_bot.2.map μ) = (A_bot.1, A_bot.2.map θ_S) :=
              hF.1 A hAI ((hμE_eq_θ A (hIE hAI)).trans hAeq)
            have hμAllE : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ_S) := fun H hHE =>
              hF.2 hμAbot H (hSccFull.symm ▸ hHE)
            refine ⟨μ, fun x hx => ?_, hμQE⟩
            rcases Finset.mem_union.mp hx with hxK | hxE
            · exact (hμK0 x hxK).trans (hθK x hxK).symm
            · rcases Finset.mem_biUnion.mp hxE with ⟨H, hHE, hxH⟩
              exact (map_eq_iff_atomVars μ θ_S).mp (hμAllE H hHE) x hxH
          -- Case 2: `I_scc ⊊ E`! Pick `B ∈ E \ I_scc` with `keyVars B ⊆ fdClosure (Q \ E) (K ∪ queryVars I_scc) ∅`
          have hExB : ∃ B ∈ E \ I_scc,
              keyVars key B ⊆ fdClosure key (Q \ E) (K ∪ queryVars I_scc) ∅ := by
            by_contra hnone
            push Not at hnone
            let Z := fdClosure key (Q \ E) (K ∪ queryVars I_scc) ∅
            have hZclosedQ : ∀ H ∈ Q, keyVars key H ⊆ Z → atomVars H ⊆ Z := by
              intro H hHQ hHk
              by_cases hHE : H ∈ E
              · by_cases hHScc : H ∈ I_scc
                · exact (Finset.subset_biUnion_of_mem atomVars hHScc).trans
                    (Finset.subset_union_right.trans (subset_fdClosure_left key _ _ _))
                · exact absurd hHk (hnone H (Finset.mem_sdiff.mpr ⟨hHE, hHScc⟩))
              · exact fdClosure_closed key (Q \ E) (K ∪ queryVars I_scc) ∅
                  (Finset.mem_sdiff.mpr ⟨hHQ, hHE⟩) hHk
            have hVC_sub_Z : fdClosure key Q K (keyVars key A_bot) ⊆ Z :=
              fdClosure_subset_of_closed key Q K (keyVars key A_bot) Z
                (Finset.subset_union_left.trans (subset_fdClosure_left key _ _ _))
                ((keyVars_subset_atomVars hkey (hwt A_bot (hEQ (hIE (hSccI hAbotScc))))).trans
                  ((Finset.subset_biUnion_of_mem atomVars hAbotScc).trans
                    (Finset.subset_union_right.trans (subset_fdClosure_left key _ _ _))))
                hZclosedQ
            have hEneDiff : (E \ I_scc).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              exact hSccFull (Finset.Subset.antisymm (hSccI.trans hIE)
                (Finset.sdiff_eq_empty_iff_subset.mp hemp))
            obtain ⟨B, hBdiff⟩ := hEneDiff
            have hBE : B ∈ E := (Finset.mem_sdiff.mp hBdiff).1
            have hBkVC : keyVars key B ⊆ fdClosure key Q K (keyVars key A_bot) := by
              rw [hEcl A_bot (hIE (hSccI hAbotScc)) B hBE]
              exact subset_fdClosure_right key Q K (keyVars key B)
            exact hnone B hBdiff (hBkVC.trans hVC_sub_Z)
          obtain ⟨B, hBdiff, hBdet⟩ := hExB
          rcases Finset.mem_sdiff.mp hBdiff with ⟨hBE, hBnScc⟩
          -- Check if `CertainFixed key (Q \ E) (K ∪ queryVars I_scc) θ_S D_rest` holds
          by_cases hcertScc : CertainFixed key (Q \ E) (K ∪ queryVars I_scc) θ_S D_rest
          swap
          · -- Option 1: `¬ CertainFixed (Q \ E) (K ∪ queryVars I_scc) θ_S D_rest` -> all of `I` is dead!
            apply hAllDeadFinish
            intro θ hθK' hθAv ⟨A, hAI, hAeq⟩ hcertθ
            apply hcertScc
            intro r_rest hr_rest
            obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
            have hμK0 : ∀ x ∈ K, μ x = α x := fun x hx =>
              (hμK x (Finset.mem_union_left _ hx)).trans (hθK' x hx)
            have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
              (map_eq_iff_atomVars μ θ).mpr (fun x hxH =>
                hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hxH⟩)))
            have hμAv : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W) := fun H hHE =>
              (hμE_eq_θ H hHE).symm ▸ hθAv H hHE
            have hF := hForce r_rest hr_rest μ hμK0 hμQE hμAv
            have hμAbot := hF.1 A hAI ((hμE_eq_θ A (hIE hAI)).trans hAeq)
            have hμScc := hF.2 hμAbot
            refine ⟨μ, fun x hx => ?_, hμQE⟩
            rcases Finset.mem_union.mp hx with hxK | hxScc
            · exact (hμK0 x hxK).trans (hθK x hxK).symm
            · rcases Finset.mem_biUnion.mp hxScc with ⟨H, hHScc, hxH⟩
              exact (map_eq_iff_atomVars μ θ_S).mp (hμScc H hHScc) x hxH
          -- Option 2: `unique_block_forcing` gives unique `k_val` on `keyVars B`!
          obtain ⟨k_val, hk_val⟩ := unique_block_forcing hkey hEQ hwt hsjf hEcl hunatt hnoE
            (hSccI.trans hIE) ⟨A_bot, hAbotScc⟩ hBE hBdet hcertScc
          -- Helper: any `μ` touching `I` at `θ_S` must equal `k_val` on `keyVars B`!
          have hForceB : ∀ r_rest, IsRepair key D_rest r_rest →
              ∀ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) →
                (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r_rest) →
                (∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W)) →
                ∀ A ∈ I, (A.1, A.2.map μ) = (A.1, A.2.map θ_S) →
                ∀ x ∈ keyVars key B, μ x = k_val x := by
            intro r_rest hr_rest μ hμK0 hμQE hμAv A hAI hAeq
            have hF := hForce r_rest hr_rest μ hμK0 hμQE hμAv
            have hμAbot := hF.1 A hAI hAeq
            have hμScc := hF.2 hμAbot
            apply hk_val r_rest hr_rest μ _ hμQE
            intro x hx
            rcases Finset.mem_union.mp hx with hxK | hxScc
            · exact (hμK0 x hxK).trans (hθK x hxK).symm
            · rcases Finset.mem_biUnion.mp hxScc with ⟨H, hHScc, hxH⟩
              exact (map_eq_iff_atomVars μ θ_S).mp (hμScc H hHScc) x hxH
          -- Subcase 2A: `B ∈ I \ I_scc`!
          by_cases hBI : B ∈ I
          · by_cases hkEq : ∀ x ∈ keyVars key B, k_val x = θ_S x
            · -- `B` is forced by `I_scc` AND `B` already forces `A_bot` -> add `B` to `I_scc`!
              let I_scc' := insert B I_scc
              have hmeas' : (D' \ blocksOf W).card * (E.card + 1) * (E.card + 1) +
                  I.card * (E.card + 1) + (E \ I_scc').card < meas := by
                have hlt : (E \ I_scc').card < (E \ I_scc).card := by
                  apply Finset.card_lt_card
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert _ _), fun heq => ?_⟩
                  have hBin : B ∈ E \ I_scc' := heq ▸ Finset.mem_sdiff.mpr ⟨hBE, hBnScc⟩
                  exact (Finset.mem_sdiff.mp hBin).2 (Finset.mem_insert_self _ _)
                omega
              apply ihM _ hmeas' W I I_scc' θ_S A_bot le_rfl hWD' hWne hWcon hIE
                (Finset.insert_subset hBI hSccI) (Finset.mem_insert_of_mem hAbotScc) hθK hIW hLS _ hDead
              intro r_rest hr_rest μ hμK0 hμQE hμAv
              have hF := hForce r_rest hr_rest μ hμK0 hμQE hμAv
              refine ⟨hF.1, fun hμAbot H hHScc' => ?_⟩
              rcases Finset.mem_insert.mp hHScc' with hHB | hHScc
              · rw [hHB]
                have hμB_k := hForceB r_rest hr_rest μ hμK0 hμQE hμAv A_bot (hSccI hAbotScc) hμAbot
                have hke : KeyEqual key (B.1, B.2.map θ_S) (B.1, B.2.map μ) :=
                  (keyEqual_map_iff hkey (hwt B (hEQ hBE)) θ_S μ).mpr (fun x hx => ((hμB_k x hx).trans (hkEq x hx)).symm)
                exact (hAv_unique W hWD' hWcon _ (Finset.mem_union_right _ (hIW B hBI)) _ (hμAv B hBE) hke).symm
              · exact hF.2 hμAbot H hHScc
            · -- `∃ x ∈ keyVars B, k_val x ≠ θ_S x` -> `B` is 100% DeadExt! Drop `B` from `I`!
              let I' := I.erase B
              have hI'sub : I' ⊆ I := Finset.erase_subset _ _
              have hI'card : I'.card + 1 = I.card := Finset.card_erase_add_one hBI
              have hmeas' : (D' \ blocksOf W).card * (E.card + 1) * (E.card + 1) +
                  I'.card * (E.card + 1) + (E \ I_scc).card < meas := by
                have : (E \ I_scc).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
                nlinarith
              apply ihM _ hmeas' W I' I_scc θ_S A_bot le_rfl hWD' hWne hWcon
                (hI'sub.trans hIE) (fun A hA => Finset.mem_erase.mpr ⟨fun h => hBnScc (h ▸ hA), hSccI hA⟩)
                hAbotScc hθK (fun A hA => hIW A (hI'sub hA))
                (hLdown _ _ (Finset.image_subset_image hI'sub) hLS) _ _
              · intro r_rest hr_rest μ hμK0 hμQE hμAv
                have hF := hForce r_rest hr_rest μ hμK0 hμQE hμAv
                exact ⟨fun A hA => hF.1 A (hI'sub hA), hF.2⟩
              · intro w hw θ hθK' hθAv ⟨A, hAE, hAw⟩ hcertθ
                rcases Finset.mem_sdiff.mp hw with ⟨hwW, hwnI'⟩
                by_cases hwS : w ∈ S
                · rcases Finset.mem_image.mp hwS with ⟨A', hA'I, rfl⟩
                  have hA'B : A' = B := by
                    by_contra hne
                    exact hwnI' (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hA'I⟩))
                  rw [hA'B] at hAw
                  have hAB : A = B := hsjf A (hEQ hAE) B (hEQ hBE) (Prod.mk.inj hAw).1
                  rw [hAB] at hAE hAw
                  obtain ⟨r_rest, hr_rest⟩ := has_repair key D_rest
                  obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
                  have hμK0 : ∀ x ∈ K, μ x = α x := fun x hx =>
                    (hμK x (Finset.mem_union_left _ hx)).trans (hθK' x hx)
                  have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
                    (map_eq_iff_atomVars μ θ).mpr (fun x hxH =>
                      hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hxH⟩)))
                  have hμAv : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W) := fun H hHE =>
                    (hμE_eq_θ H hHE).symm ▸ hθAv H hHE
                  have hμB_eq : (B.1, B.2.map μ) = (B.1, B.2.map θ_S) :=
                    (hμE_eq_θ B hBE).trans hAw
                  have hμB_k := hForceB r_rest hr_rest μ hμK0 hμQE hμAv B hBI hμB_eq
                  apply hkEq
                  intro x hx
                  have h1 := hμB_k x hx
                  have h2 := (map_eq_iff_atomVars μ θ_S).mp hμB_eq x
                    (keyVars_subset_atomVars hkey (hwt B (hEQ hBE)) hx)
                  exact h1.symm.trans h2
                · exact hDead w (Finset.mem_sdiff.mpr ⟨hwW, hwS⟩) θ hθK' hθAv ⟨A, hAE, hAw⟩ hcertθ
          -- Subcase 2B: `B ∈ E \ I`! Check the `B`-block `blk_B` with key `k_val`!
          let u_key : Term n := (B.1, B.2.map k_val)
          by_cases hBlkFresh : ∃ u ∈ D' \ blocksOf W, KeyEqual key u_key u
          swap
          · -- `blk_B` is either empty in `D`, or in `blocksOf P`, or in `blocksOf W` (all of which kill `I`!)
            apply hAllDeadFinish
            intro θ hθK' hθAv ⟨A, hAI, hAeq⟩ hcertθ
            obtain ⟨r_rest, hr_rest⟩ := has_repair key D_rest
            obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
            have hμK0 : ∀ x ∈ K, μ x = α x := fun x hx =>
              (hμK x (Finset.mem_union_left _ hx)).trans (hθK' x hx)
            have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
              (map_eq_iff_atomVars μ θ).mpr (fun x hxH =>
                hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hxH⟩)))
            have hμAv : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W) := fun H hHE =>
              (hμE_eq_θ H hHE).symm ▸ hθAv H hHE
            have hμB_k := hForceB r_rest hr_rest μ hμK0 hμQE hμAv A hAI ((hμE_eq_θ A (hIE hAI)).trans hAeq)
            have hke : KeyEqual key u_key (B.1, B.2.map θ) := by
              rw [← hμE_eq_θ B hBE]
              exact (keyEqual_map_iff hkey (hwt B (hEQ hBE)) k_val μ).mpr (fun x hx => (hμB_k x hx).symm)
            rcases Finset.mem_union.mp (hθAv B hBE) with hBPW | hBrem
            · rcases Finset.mem_union.mp hBPW with hBP | hBW
              · exact hPsafe θ hθK' (fun H hHE => hAvPW_subP (hθAv H hHE)) ⟨B, hBE, hBP⟩ hcertθ
              · have hBnS : (B.1, B.2.map θ) ∉ S := by
                  intro hBS
                  rcases Finset.mem_image.mp hBS with ⟨A', hA'I, heqA'⟩
                  have hBA' : B = A' := hsjf B (hEQ hBE) A' (hEQ (hIE hA'I)) (congrArg Prod.fst heqA').symm
                  exact hBI (hBA' ▸ hA'I)
                exact hDead _ (Finset.mem_sdiff.mpr ⟨hBW, hBnS⟩) θ hθK' hθAv ⟨B, hBE, rfl⟩ hcertθ
            · apply hBlkFresh
              refine ⟨(B.1, B.2.map θ), ?_, hke⟩
              rcases Finset.mem_sdiff.mp hBrem with ⟨hBD_E, hBnBPW⟩
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hBD_E, fun hBP => hBnBPW ?_⟩, fun hBW => hBnBPW ?_⟩
              · rcases Finset.mem_filter.mp hBP with ⟨_, p, hpP, hup⟩
                exact Finset.mem_filter.mpr ⟨hBD_E, p, Finset.mem_union_left _ hpP, hup⟩
              · rcases Finset.mem_filter.mp hBW with ⟨_, p, hpW, hup⟩
                exact Finset.mem_filter.mpr ⟨hBD_E, p, Finset.mem_union_right _ hpW, hup⟩
          -- `blk_B` IS fresh in `D' \ blocksOf W`! Query Duplicator (`L S`) on `blk_B`!
          obtain ⟨u_blk, hu_blk, hke_ublk⟩ := hBlkFresh
          have hSsubD : S ⊆ D := fun w hw => by
            rcases Finset.mem_image.mp hw with ⟨A, hAI, rfl⟩
            exact hDEsub (hD'sub (hWD' (hIW A hAI)))
          have hScardQ : S.card ≤ Q.card :=
            Finset.card_image_le.trans (Finset.card_le_card (hIE.trans hEQ))
          obtain ⟨v, hvD, huv, hstay⟩ := (hL.2 S hLS hSsubD hScardQ).2 u_blk
            (hDEsub (hD'sub (Finset.sdiff_subset hu_blk)))
          have hvD' : v ∈ D' := hD'closed u_blk (Finset.sdiff_subset hu_blk) v hvD huv
          have hvnBW : v ∉ blocksOf W := by
            intro hvBW
            rcases Finset.mem_filter.mp hvBW with ⟨_, p, hpW, hvp⟩
            exact (Finset.mem_sdiff.mp hu_blk).2
              (Finset.mem_filter.mpr ⟨hD'sub (Finset.sdiff_subset hu_blk), p, hpW, chain huv hvp⟩)
          have hke_v : KeyEqual key u_key v := chain hke_ublk huv
          let W' := insert v W
          have hW'D' : W' ⊆ D' := Finset.insert_subset hvD' hWD'
          have hW'con : IsRepair key W' W' := by
            rw [consistent]
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hxW <;>
              rcases Finset.mem_insert.mp hy with rfl | hyW
            · rfl
            · exact absurd (Finset.mem_filter.mpr ⟨hD'sub hvD', y, hyW, hxy⟩) hvnBW
            · exact absurd (Finset.mem_filter.mpr ⟨hD'sub hvD', x, hxW, swap hxy⟩) hvnBW
            · exact unique_key hWcon hxW hyW hxy
          have hAvW'_subW : avail (P ∪ W') ⊆ avail (P ∪ W) :=
            hAv_mono W W' (Finset.subset_insert _ _) hW'D' hW'con
          have hRemDec : (D' \ blocksOf W').card < (D' \ blocksOf W).card := by
            have hBsub : blocksOf W ⊆ blocksOf W' := fun x hx => by
              rcases Finset.mem_filter.mp hx with ⟨hxE, p, hpW, hxp⟩
              exact Finset.mem_filter.mpr ⟨hxE, p, Finset.mem_insert_of_mem hpW, hxp⟩
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBsub, fun heq => ?_⟩
            have hvin : v ∈ D' \ blocksOf W' := heq.symm ▸ Finset.mem_sdiff.mpr ⟨hvD', hvnBW⟩
            exact (Finset.mem_sdiff.mp hvin).2
              (Finset.mem_filter.mpr ⟨hD'sub hvD', v, Finset.mem_insert_self _ _, same key v⟩)
          -- Helper: any `μ` matching `Q \ E` in `r_rest` and `E` in `avail (P ∪ W')` that touches `I`
          -- MUST satisfy `(B.1, B.2.map μ) = v`!
          have hForceV : ∀ r_rest, IsRepair key D_rest r_rest →
              ∀ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) →
                (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r_rest) →
                (∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W')) →
                ∀ A ∈ I, (A.1, A.2.map μ) = (A.1, A.2.map θ_S) →
                (B.1, B.2.map μ) = v := by
            intro r_rest hr_rest μ hμK0 hμQE hμAv' A hAI hAeq
            have hμB_k := hForceB r_rest hr_rest μ hμK0 hμQE (fun H hHE => hAvW'_subW (hμAv' H hHE)) A hAI hAeq
            have hke1 : KeyEqual key v (B.1, B.2.map μ) :=
              chain (swap hke_v) ((keyEqual_map_iff hkey (hwt B (hEQ hBE)) k_val μ).mpr (fun x hx => (hμB_k x hx).symm))
            exact (hAv_unique W' hW'D' hW'con v (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
              _ (hμAv' B hBE) hke1).symm
          -- Check if `v` matches `(B, K, α)` at all
          by_cases hmatchV : ∃ θ_v : ℕ → ℕ, (∀ x ∈ K, θ_v x = α x) ∧ (B.1, B.2.map θ_v) = v
          swap
          · -- `v` doesn't even match `(B, K, α)` -> BOTH `v` and all of `I` are DeadExt -> DONE!
            refine ⟨W', Finset.subset_insert _ _, hW'D', hW'con,
              Finset.union_subset hPsub (hW'D'.trans hD'sub), hPW_con W' hW'D' hW'con, ?_⟩
            intro θ hθK' hθAv' ⟨A, hAE, hAPW'⟩ hcertθ
            rcases Finset.mem_union.mp hAPW' with hAP | hAW'
            · exact hPsafe θ hθK' (fun H hHE => hAvPW_subP (hAvW'_subW (hθAv' H hHE))) ⟨A, hAE, hAP⟩ hcertθ
            · rcases Finset.mem_insert.mp hAW' with hAv | hAW
              · have hAB : A = B := hsjf A (hEQ hAE) B (hEQ hBE)
                  ((congrArg Prod.fst hAv).trans hke_v.1.symm)
                subst hAB
                exact hmatchV ⟨θ, hθK', hAv⟩
              · by_cases hAS : (A.1, A.2.map θ) ∈ S
                · rcases Finset.mem_image.mp hAS with ⟨A', hA'I, heqA'⟩
                  have hAA' : A = A' := hsjf A (hEQ hAE) A' (hEQ (hIE hA'I)) (congrArg Prod.fst heqA').symm
                  subst hAA'
                  obtain ⟨r_rest, hr_rest⟩ := has_repair key D_rest
                  obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
                  have hμK0 : ∀ x ∈ K, μ x = α x := fun x hx =>
                    (hμK x (Finset.mem_union_left _ hx)).trans (hθK' x hx)
                  have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
                    (map_eq_iff_atomVars μ θ).mpr (fun x hxH =>
                      hμK x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hxH⟩)))
                  have hμAv' : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W') := fun H hHE =>
                    (hμE_eq_θ H hHE).symm ▸ hθAv' H hHE
                  have hμBv := hForceV r_rest hr_rest μ hμK0 hμQE hμAv' A hA'I ((hμE_eq_θ A (hIE hA'I)).trans heqA'.symm)
                  exact hmatchV ⟨μ, hμK0, hμBv⟩
                · exact hDead _ (Finset.mem_sdiff.mpr ⟨hAW, hAS⟩) θ hθK'
                    (fun H hHE => hAvW'_subW (hθAv' H hHE)) ⟨A, hAE, rfl⟩ hcertθ
          -- `v` matches `(B, K, α)` via `θ_v`! Drop `I_kill`, keep `insert B (I \ I_kill)`, new sink `B`!
          obtain ⟨θ_v, hθ_vK, hθ_vv⟩ := hmatchV
          let I_kill := I.filter (fun A => ∃ x ∈ atomVars A, x ∈ atomVars B ∧ θ_v x ≠ θ_S x)
          let I_next := insert B (I \ I_kill)
          let θ_next : ℕ → ℕ := fun x => if x ∈ atomVars B then θ_v x else θ_S x
          have hInextE : I_next ⊆ E := Finset.insert_subset hBE (Finset.sdiff_subset.trans hIE)
          have hθnextK : ∀ x ∈ K, θ_next x = α x := fun x hx => by
            dsimp only [θ_next]; split_ifs <;> [exact hθ_vK x hx; exact hθK x hx]
          have hθnextB : (B.1, B.2.map θ_next) = v := by
            rw [← hθ_vv, map_eq_iff_atomVars]
            intro x hxB; simp [θ_next, hxB]
          have hθnextOld : ∀ A ∈ I \ I_kill, (A.1, A.2.map θ_next) = (A.1, A.2.map θ_S) := by
            intro A hA
            rcases Finset.mem_sdiff.mp hA with ⟨hAI, hAnK⟩
            rw [map_eq_iff_atomVars]
            intro x hxA
            dsimp only [θ_next]
            split_ifs with hxB
            · by_contra hne
              exact hAnK (Finset.mem_filter.mpr ⟨hAI, x, hxA, hxB, hne⟩)
            · rfl
          have hI_next_W' : ∀ A ∈ I_next, (A.1, A.2.map θ_next) ∈ W' := by
            intro A hA
            rcases Finset.mem_insert.mp hA with rfl | hAold
            · rw [hθnextB]; exact Finset.mem_insert_self _ _
            · rw [hθnextOld A hAold]
              exact Finset.mem_insert_of_mem (hIW A (Finset.sdiff_subset hAold))
          have hSnext_sub : I_next.image (fun A => (A.1, A.2.map θ_next)) ⊆ insert v S := by
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨A, hA, rfl⟩
            rcases Finset.mem_insert.mp hA with rfl | hAold
            · rw [hθnextB]; exact Finset.mem_insert_self _ _
            · rw [hθnextOld A hAold]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.sdiff_subset hAold))
          have hLSnext : L (I_next.image (fun A => (A.1, A.2.map θ_next))) :=
            hstay _ hSnext_sub (Finset.card_image_le.trans (Finset.card_le_card (hInextE.trans hEQ)))
          have hmeas' : (D' \ blocksOf W').card * (E.card + 1) * (E.card + 1) +
              I_next.card * (E.card + 1) + (E \ {B}).card < meas := by
            have h1 : I_next.card ≤ E.card := Finset.card_le_card hInextE
            have h2 : (E \ {B}).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
            have h3 : (D' \ blocksOf W').card + 1 ≤ (D' \ blocksOf W).card := hRemDec
            have hsub : I_next.card * (E.card + 1) + (E \ {B}).card < (E.card + 1) * (E.card + 1) := by
              nlinarith
            have hmul : ((D' \ blocksOf W').card + 1) * (E.card + 1) * (E.card + 1) ≤
                (D' \ blocksOf W).card * (E.card + 1) * (E.card + 1) := by
              gcongr
            nlinarith
          have hForceNext : ∀ r_rest, IsRepair key D_rest r_rest →
              ∀ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) →
                (∀ H ∈ Q \ E, (H.1, H.2.map μ) ∈ r_rest) →
                (∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W')) →
                (∀ A ∈ I_next, (A.1, A.2.map μ) = (A.1, A.2.map θ_next) →
                  (B.1, B.2.map μ) = (B.1, B.2.map θ_next)) ∧
                ((B.1, B.2.map μ) = (B.1, B.2.map θ_next) →
                  ∀ A ∈ ({B} : Finset (Term n)), (A.1, A.2.map μ) = (A.1, A.2.map θ_next)) := by
            intro r_rest hr_rest μ hμK0 hμQE hμAv'
            refine ⟨fun A hA hAeq => ?_, fun hμB A hAsing => by
              rw [Finset.mem_singleton.mp hAsing]; exact hμB⟩
            rcases Finset.mem_insert.mp hA with rfl | hAold
            · exact hAeq
            · rw [hθnextOld A hAold] at hAeq
              rw [hθnextB]
              exact hForceV r_rest hr_rest μ hμK0 hμQE hμAv' A (Finset.sdiff_subset hAold) hAeq
          have hDeadNext : ∀ w ∈ W' \ I_next.image (fun A => (A.1, A.2.map θ_next)),
              ∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
                (∀ A ∈ E, (A.1, A.2.map θ) ∈ avail (P ∪ W')) →
                (∃ A ∈ E, (A.1, A.2.map θ) = w) →
                ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest := by
            intro w hw θ hθK' hθAv' ⟨A, hAE, hAw⟩ hcertθ
            rcases Finset.mem_sdiff.mp hw with ⟨hwW', hwnSnext⟩
            rcases Finset.mem_insert.mp hwW' with rfl | hwW
            · exact absurd (Finset.mem_image.mpr ⟨B, Finset.mem_insert_self _ _, hθnextB⟩) hwnSnext
            · by_cases hwS : w ∈ S
              · rcases Finset.mem_image.mp hwS with ⟨A', hA'I, rfl⟩
                have hA'kill : A' ∈ I_kill := by
                  by_contra hnK
                  have hA'mem : A' ∈ I_next := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hA'I, hnK⟩)
                  have heq : (A'.1, A'.2.map θ_next) = (A'.1, A'.2.map θ_S) :=
                    hθnextOld A' (Finset.mem_sdiff.mpr ⟨hA'I, hnK⟩)
                  exact hwnSnext (heq ▸ Finset.mem_image_of_mem _ hA'mem)
                have hAA' : A = A' := hsjf A (hEQ hAE) A' (hEQ (hIE hA'I)) (Prod.mk.inj hAw).1
                rcases hAA' with rfl
                rcases (Finset.mem_filter.mp hA'kill).2 with ⟨x, hxA, hxB, hne_x⟩
                obtain ⟨r_rest, hr_rest⟩ := has_repair key D_rest
                obtain ⟨μ, hμK, hμQE⟩ := hcertθ r_rest hr_rest
                have hμK0 : ∀ y ∈ K, μ y = α y := fun y hy =>
                  (hμK y (Finset.mem_union_left _ hy)).trans (hθK' y hy)
                have hμE_eq_θ : ∀ H ∈ E, (H.1, H.2.map μ) = (H.1, H.2.map θ) := fun H hHE =>
                  (map_eq_iff_atomVars μ θ).mpr (fun y hyH =>
                    hμK y (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨H, hHE, hyH⟩)))
                have hμAv' : ∀ H ∈ E, (H.1, H.2.map μ) ∈ avail (P ∪ W') := fun H hHE =>
                  (hμE_eq_θ H hHE).symm ▸ hθAv' H hHE
                have hμAeq : (A.1, A.2.map μ) = (A.1, A.2.map θ_S) :=
                  (hμE_eq_θ A (hIE hA'I)).trans hAw
                have hμBv : (B.1, B.2.map μ) = v := hForceV r_rest hr_rest μ hμK0 hμQE hμAv' A hA'I hμAeq
                have h1 : μ x = θ_S x := (map_eq_iff_atomVars μ θ_S).mp hμAeq x hxA
                have h2 : μ x = θ_v x := (map_eq_iff_atomVars μ θ_v).mp (hμBv.trans hθ_vv.symm) x hxB
                exact hne_x (h2.symm.trans h1)
              · exact hDead w (Finset.mem_sdiff.mpr ⟨hwW, hwS⟩) θ hθK'
                  (fun H hHE => hAvW'_subW (hθAv' H hHE)) ⟨A, hAE, hAw⟩ hcertθ
          obtain ⟨W_fin, hW'fin, hWfinD', hWfinCon, hSafeFin⟩ :=
            ihM _ hmeas' W' I_next {B} θ_next B le_rfl hW'D' ⟨v, Finset.mem_insert_self _ _⟩ hW'con
              hInextE (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
              (Finset.mem_singleton_self _) hθnextK hI_next_W' hLSnext hForceNext hDeadNext
          exact ⟨W_fin, (Finset.subset_insert _ _).trans hW'fin, hWfinD', hWfinCon, hSafeFin⟩
      -- Launch `hWalkRec` from `W = {u₀}, I = {A₀}, I_scc = {A₀}, θ_S = θ₀, A_bot = A₀`!
      have hW0con : IsRepair key ({u₀} : Finset _) {u₀} := by
        rw [consistent]; intro x hx y hy _
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      have hW0sub : ({u₀} : Finset _) ⊆ D' := Finset.singleton_subset_iff.mpr hu₀D'
      have hA0_I : ({A₀} : Finset _) ⊆ E := Finset.singleton_subset_iff.mpr hA₀E
      have hImg0 : ({A₀} : Finset (Term n)).image (fun A => (A.1, A.2.map θ₀)) = {u₀} := by
        rw [Finset.image_singleton, hθ₀u₀]
      have hL0' : L (({A₀} : Finset (Term n)).image (fun A => (A.1, A.2.map θ₀))) := by
        rw [hImg0]; exact hLu₀
      have hDead0 : ∀ w ∈ ({u₀} : Finset (Term n)) \ ({A₀} : Finset (Term n)).image (fun A => (A.1, A.2.map θ₀)),
          ∀ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) →
            (∀ A ∈ E, (A.1, A.2.map θ) ∈ avail (P ∪ {u₀})) →
            (∃ A ∈ E, (A.1, A.2.map θ) = w) →
            ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest := by
        rw [hImg0, Finset.sdiff_self]; intro w hw; exact absurd hw (Finset.notMem_empty w)
      obtain ⟨W_fin, hW0fin, hWfinD', hWfinCon, hSafeFin⟩ :=
        hWalkRec _ {u₀} {A₀} {A₀} θ₀ A₀ le_rfl hW0sub ⟨u₀, Finset.mem_singleton_self _⟩ hW0con
          hA0_I (Finset.Subset.refl _) (Finset.mem_singleton_self _) hθ₀K
          (fun A hA => by rw [Finset.mem_singleton.mp hA, hθ₀u₀]; exact Finset.mem_singleton_self _)
          hL0'
          (fun _ _ _ _ _ _ => ⟨fun A hA h => by rw [Finset.mem_singleton.mp hA] at h; exact h,
            fun h A hA => by rw [Finset.mem_singleton.mp hA]; exact h⟩)
          hDead0
      have hBsub : blocksOf P ⊆ blocksOf (P ∪ W_fin) := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxE, p, hpP, hxp⟩
        exact Finset.mem_filter.mpr ⟨hxE, p, Finset.mem_union_left _ hpP, hxp⟩
      refine ⟨P ∪ W_fin, hSafeFin, ?_⟩
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hBsub, fun heq => ?_⟩
      have hu₀in : u₀ ∈ D_E \ blocksOf (P ∪ W_fin) := heq.symm ▸ hu₀D'
      exact (Finset.mem_sdiff.mp hu₀in).2
        (Finset.mem_filter.mpr ⟨hD'sub hu₀D', u₀, Finset.mem_union_right _ (hW0fin (Finset.mem_singleton_self _)),
          same key u₀⟩)
    -- Iterate `hWalkExtend` to obtain a full repair `P` of `D_E` satisfying `SafeClosedExt P`!
    have hFullP : ∀ k : ℕ, ∀ P : Finset (Term n), SafeClosedExt P → (D_E \ blocksOf P).card ≤ k →
        ∃ P_full : Finset (Term n), IsRepair key D_E P_full ∧ SafeClosedExt P_full := by
      intro k
      induction k with
      | zero =>
        intro P hP h0
        have hemp : D_E \ blocksOf P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
        have hsub : D_E ⊆ blocksOf P := Finset.sdiff_eq_empty_iff_subset.mp hemp
        refine ⟨P, repair_iff.mpr ⟨hP.1, fun u hu => ?_, (consistent.mp hP.2.1)⟩, hP⟩
        rcases Finset.mem_filter.mp (hsub hu) with ⟨_, p, hpP, hup⟩
        exact ⟨p, hpP, hup⟩
      | succ k ihK =>
        intro P hP hle
        by_cases hemp : (D_E \ blocksOf P).Nonempty
        · obtain ⟨P', hP', hlt⟩ := hWalkExtend P hP hemp
          exact ihK P' hP' (by omega)
        · rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hsub : D_E ⊆ blocksOf P := Finset.sdiff_eq_empty_iff_subset.mp hemp
          refine ⟨P, repair_iff.mpr ⟨hP.1, fun u hu => ?_, (consistent.mp hP.2.1)⟩, hP⟩
          rcases Finset.mem_filter.mp (hsub hu) with ⟨_, p, hpP, hup⟩
          exact ⟨p, hpP, hup⟩
    have hEmptySafe : SafeClosedExt ∅ :=
      ⟨Finset.empty_subset _, consistent.mpr (by simp), fun _ _ _ ⟨_, _, h⟩ => absurd h (by simp)⟩
    obtain ⟨P_full, hPfullRep, hPfullSub, hPfullCon, hPfullSafe⟩ :=
      hFullP (D_E \ blocksOf ∅).card ∅ hEmptySafe le_rfl
    -- Note `avail P_full = P_full` because `P_full` is a full repair of `D_E`!
    have hAvFull : avail P_full = P_full := by
      have hcov : D_E ⊆ blocksOf P_full := fun u hu => by
        obtain ⟨p, hp, hup⟩ := (hPfullRep.2 u hu).exists
        exact Finset.mem_filter.mpr ⟨hu, p, hp, hup⟩
      simp [avail, Finset.sdiff_eq_empty_iff_subset.mpr hcov]
    -- Combine counter-repairs across all `E`-matches `s ∈ P_full.powerset` via `unattacked_combine_finset`!
    let M := P_full.powerset
    have hM : ∀ s ∈ M, ∃ r, IsRepair key D_rest r ∧
        ¬ ∃ μ : ℕ → ℕ, (∀ x ∈ K, μ x = α x) ∧
          (∀ A ∈ Q, (A.1, A.2.map μ) ∈ P_full ∪ r) ∧
          E.image (fun A => (A.1, A.2.map μ)) = s := by
      intro s _
      by_cases hexθ : ∃ θ : ℕ → ℕ, (∀ x ∈ K, θ x = α x) ∧
          E.image (fun A => (A.1, A.2.map θ)) = s ∧ ∀ A ∈ E, (A.1, A.2.map θ) ∈ P_full
      · obtain ⟨θ, hθK, hθImg, hθP⟩ := hexθ
        obtain ⟨A₀, hA₀E⟩ := hEne
        have hnotCert : ¬ CertainFixed key (Q \ E) (K ∪ queryVars E) θ D_rest :=
          hPfullSafe θ hθK (fun A hAE => hAvFull.symm ▸ hθP A hAE) ⟨A₀, hA₀E, hθP A₀ hA₀E⟩
        unfold CertainFixed at hnotCert
        push Not at hnotCert
        obtain ⟨r, hr, hnotSat⟩ := hnotCert
        refine ⟨r, hr, ?_⟩
        rintro ⟨μ, hμK, hμQ, hμImg⟩
        apply hnotSat
        refine ⟨μ, fun x hx => ?_, fun A hA => ?_⟩
        · rcases Finset.mem_union.mp hx with hxK | hxE
          · exact (hμK x hxK).trans (hθK x hxK).symm
          · rcases Finset.mem_biUnion.mp hxE with ⟨A, hAE, hxA⟩
            have hA_in : (A.1, A.2.map μ) ∈ E.image (fun H => (H.1, H.2.map θ)) := by
              rw [hθImg, ← hμImg]; exact Finset.mem_image_of_mem _ hAE
            rcases Finset.mem_image.mp hA_in with ⟨A', hA'E, heqA'⟩
            have hAA' : A = A' := hsjf A (hEQ hAE) A' (hEQ hA'E) (congrArg Prod.fst heqA').symm
            subst hAA'
            exact (map_eq_iff_atomVars μ θ).mp heqA'.symm x hxA
        · rcases Finset.mem_sdiff.mp hA with ⟨hAQ, hAnE⟩
          rcases Finset.mem_union.mp (hμQ A hAQ) with hAP | hAr
          · obtain ⟨A', hA'E, hAA'⟩ := hDE_sym _ (hPfullSub hAP)
            exact absurd (hsjf A hAQ A' (hEQ hA'E) hAA' ▸ hA'E) hAnE
          · exact hAr
      · obtain ⟨r, hr⟩ := has_repair key D_rest
        refine ⟨r, hr, ?_⟩
        rintro ⟨μ, hμK, hμQ, hμImg⟩
        apply hexθ
        refine ⟨μ, hμK, hμImg, fun A hAE => ?_⟩
        rcases Finset.mem_union.mp (hμQ A (hEQ hAE)) with hAP | hAr
        · exact hAP
        · exact absurd rfl (hDR_sym _ (hr.1 hAr) A hAE)
    obtain ⟨r_rest, hr_rest, hnotAll⟩ := unattacked_combine_finset hkey hEQ hwt hsjf hunatt
      hPfullCon (fun u hu => hDE_sym u (hPfullSub hu)) hDR_sym M hM
    -- `P_full ∪ r_rest` is a repair of `D` avoiding `(Q, K, α)`!
    have hRepD : IsRepair key D (P_full ∪ r_rest) := by
      have hDunion : D = D_E ∪ D_rest := by
        ext u; simp only [D_E, D_rest, Finset.mem_union, Finset.mem_filter]
        by_cases h : ∃ A ∈ E, u.1 = A.1 <;> simp [h]
      rw [hDunion]
      exact combine hPfullRep hr_rest (fun u hu v hv huv => by
        obtain ⟨A, hAE, huA⟩ := hDE_sym u hu
        exact hDR_sym v hv A hAE (huv.1.symm.trans huA))
    obtain ⟨μ, hμK, hμQ⟩ := hcert (P_full ∪ r_rest) hRepD
    apply hnotAll
    refine ⟨μ, hμK, hμQ, Finset.mem_powerset.mpr ?_⟩
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨A, hAE, rfl⟩
    rcases Finset.mem_union.mp (hμQ A (hEQ hAE)) with hAP | hAr
    · exact hAP
    · exact absurd rfl (hDR_sym _ (hr_rest.1 hAr) A hAE)

end WidthCompleteness

/-! ### Theorem 2: Strong Cycle Yields a Universal Strong Pair `(F, G)` -/

section StrongPair

variable {n : ℕ}

/-- A strong pair `(F, G)` in `Q` (with `K = ∅`):
1. `F ↝ G` in `G(Q)`,
2. `keyVars F ⊄ V_G := cl(Q, ∅, keyVars G)`,
3. Some variable `z* ∈ (atomVars F ∪ U_F) \ U_G` is reachable from `G` via a `VarPath` avoiding `U_G`. -/
def IsStrongPair (key : Fin n → Finset ℕ) (Q : Finset (Term n)) (F G : Term n) : Prop :=
  F ∈ Q ∧ G ∈ Q ∧ F ≠ G ∧
  Attack key Q ∅ F G ∧
  ¬ (keyVars key F ⊆ fdClosure key Q ∅ (keyVars key G)) ∧
  ∃ A ∈ Q, ∃ z ∈ atomVars A,
    VarPath Q (fdClosure key (Q.erase G) ∅ (keyVars key G)) G A ∧
    z ∈ atomVars F ∪ fdClosure key (Q.erase F) ∅ (keyVars key F) ∧
    z ∉ fdClosure key (Q.erase G) ∅ (keyVars key G)

/-- Extract a simple (nodup) directed path from `Relation.ReflTransGen`. -/
lemma reflTransGen_exists_simple_list {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l ≠ [] ∧ l.Nodup ∧ l.head? = some a ∧ l.getLast? = some b ∧
      ∀ i : ℕ, (hi : i + 1 < l.length) → R l[i] l[i + 1] := by
  induction h with
  | refl =>
    exact ⟨[a], by simp, List.nodup_singleton a, rfl, rfl, fun i hi => by simp at hi⟩
  | @tail c d hac hcd ih =>
    obtain ⟨l, hne, hnodup, hhead, hlast, hstep⟩ := ih
    by_cases hd : d ∈ l
    · obtain ⟨k, hk, hlk⟩ := List.getElem_of_mem hd
      let l' := l.take (k + 1)
      have hl'len : l'.length = k + 1 := by simp [l', Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      refine ⟨l', by intro h; have := congrArg List.length h; rw [hl'len] at this; simp at this, hnodup.take, ?_, ?_, ?_⟩
      · cases l with
        | nil => exact absurd rfl hne
        | cons x xs => simpa [l'] using hhead
      · rw [List.getLast?_eq_getElem?, hl'len]
        simp only [Nat.add_sub_cancel, l', List.getElem?_take_of_lt (Nat.lt_succ_self k),
          List.getElem?_eq_getElem hk, hlk]
      · intro i hi
        have hik : i + 1 < k + 1 := hl'len ▸ hi
        have hilt : i + 1 < l.length := lt_of_lt_of_le hik (Nat.succ_le_of_lt hk)
        simpa [l', List.getElem_take] using hstep i hilt
    · refine ⟨l ++ [d], by simp, List.nodup_append.mpr ⟨hnodup, List.nodup_singleton d,
        fun x hx y hy => by rw [List.mem_singleton.mp hy]; exact fun heq => hd (heq ▸ hx)⟩,
        ?_, by simp, ?_⟩
      · cases l with
        | nil => exact absurd rfl hne
        | cons x xs => simpa using hhead
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hi2 : i + 1 < l.length
        · have hi1 : i < l.length := Nat.lt_of_succ_lt hi2
          rw [List.getElem_append_left hi1, List.getElem_append_left hi2]
          exact hstep i hi2
        · have hieq : i + 1 = l.length := by omega
          have hi1 : i < l.length := by omega
          rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
          simp only [hieq, Nat.sub_self, List.getElem_cons_zero]
          have hlast_eq : l[i] = c := by
            rw [List.getLast?_eq_getElem?] at hlast
            have hi_eq' : l.length - 1 = i := by omega
            rw [hi_eq', List.getElem?_eq_getElem hi1, Option.some.injEq] at hlast
            exact hlast
          rw [hlast_eq]
          exact hcd

lemma nodup_getElem_inj {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j :=
  congrArg Fin.val (List.nodup_iff_injective_getElem.mp h (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-- Theorem 2: Every strong cycle in `G(Q)` yields a universal strong pair `(F, G)`. -/
theorem strong_cycle_gives_strong_pair {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {Q : Finset (Term n)} (hwt : ∀ A ∈ Q, A.2.length = ar A.1)
    (hcyc : HasStrongCycle key Q ∅) :
    ∃ F G, IsStrongPair key Q F G := by
  classical
  let HasLen (k : ℕ) : Prop :=
    ∃ hk2 : 2 ≤ k, ∃ l : List (Term n), ∃ hlen : l.length = k, l.Nodup ∧
      (∀ A ∈ l, A ∈ Q) ∧
      StrongAttack key Q ∅ (l[k - 1]'(by omega)) (l[0]'(by omega)) ∧
      ∀ i : ℕ, (hi : i + 1 < k) → Attack key Q ∅ (l[i]'(by omega)) (l[i + 1]'(by omega))
  have hexLen : ∃ k, HasLen k := by
    obtain ⟨F_end, F_start, hStr, hPath⟩ := hcyc
    obtain ⟨l, hne, hnodup, hhead, hlast, hstep⟩ := reflTransGen_exists_simple_list hPath
    have hlen2 : 2 ≤ l.length := by
      cases l with
      | nil => exact absurd rfl hne
      | cons a tl =>
        cases tl with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          exact absurd (hhead.symm.trans hlast).symm hStr.1.2.2.1
        | cons b tl' => simp
    refine ⟨l.length, hlen2, l, rfl, hnodup, ?_, ?_, fun i hi => hstep i hi⟩
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      by_cases hi1 : i + 1 < l.length
      · exact (hstep i hi1).1
      · have hieq : l[i] = F_end := by
          have h1 : l[i] = l[l.length - 1]'(by omega) := by congr 1; omega
          rw [h1]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
          exact hlast
        rw [hieq]; exact hStr.1.1
    · have h0 : l[0]'(by omega) = F_start := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hhead
        exact hhead
      have hlast' : l[l.length - 1]'(by omega) = F_end := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hlast
        exact hlast
      rw [h0, hlast']; exact hStr
  let k := Nat.find hexLen
  have hk_spec : HasLen k := Nat.find_spec hexLen
  have hk_min : ∀ k' < k, ¬ HasLen k' := fun k' hk' => Nat.find_min hexLen hk'
  rcases hk_spec with ⟨hk2, l, hlen, hnodup, hlQ, hStrLast, hChain⟩
  let V (i : ℕ) (hi : i < k) : Finset ℕ := fdClosure key Q ∅ (keyVars key (l[i]'(hlen.symm ▸ hi)))
  let U (i : ℕ) (hi : i < k) : Finset ℕ :=
    fdClosure key (Q.erase (l[i]'(hlen.symm ▸ hi))) ∅ (keyVars key (l[i]'(hlen.symm ▸ hi)))
  -- Case 1: `k = 2`!
  by_cases hkEq2 : k = 2
  · let F := l[0]'(by omega)
    let G := l[1]'(by omega)
    have hFG : Attack key Q ∅ F G := hChain 0 (by omega)
    have hGF_str : StrongAttack key Q ∅ G F := by
      have h1 : l[k - 1]'(by omega) = G := by dsimp only [G]; congr 1; omega
      simpa only [F, h1] using hStrLast
    have hneFG : F ≠ G := hFG.2.2.1
    obtain ⟨x, hxF, hxUG⟩ := attack_exists_var_target hGF_str.1
    refine ⟨F, G, hFG.1, hFG.2.1, hneFG, hFG, hGF_str.2, F, hFG.1, x, hxF,
      hGF_str.1.2.2.2, Finset.mem_union_left _ hxF, hxUG⟩
  -- Case 2: `3 ≤ k`!
  have hk3 : 3 ≤ k := by omega
  -- Find an index `i < k - 1` such that `¬ (V i ⊆ V (i + 1))` (i.e. `keyVars (l[i]) ⊄ V (i + 1)`)
  have hexI : ∃ i : ℕ, ∃ hi : i + 1 < k, ¬ (keyVars key (l[i]'(by omega)) ⊆ V (i + 1) hi) := by
    by_contra hall
    push Not at hall
    have hinc : ∀ j : ℕ, (hj : j < k) → V 0 (by omega) ⊆ V j hj := by
      intro j
      induction j with
      | zero => intro _; exact Finset.Subset.refl _
      | succ j ih =>
        intro hj
        exact (ih (by omega)).trans (fdClosure_trans key Q ∅ _ _ (hall j hj))
    exact hStrLast.2 ((subset_fdClosure_right key Q ∅ _).trans (hinc (k - 1) (by omega)))
  obtain ⟨i, hi, hnotSub⟩ := hexI
  -- Subcase 2a: `¬ Attack key Q ∅ l[i] l[(i + 2) % k]`!
  let i2 := if i + 2 < k then i + 2 else 0
  have hi2 : i2 < k := by dsimp only [i2]; split_ifs <;> omega
  have hAtt_i1_i2 : Attack key Q ∅ (l[i + 1]'(by omega)) (l[i2]'(by omega)) := by
    dsimp only [i2]
    split_ifs with hlt
    · exact hChain (i + 1) hlt
    · have h1 : l[i + 1]'(by omega) = l[k - 1]'(by omega) := by congr 1; omega
      rw [h1]; exact hStrLast.1
  by_cases hshort : Attack key Q ∅ (l[i]'(by omega)) (l[i2]'(by omega))
  swap
  · -- `F = l[i], G = l[i+1]` works immediately!
    let F := l[i]'(by omega)
    let G := l[i + 1]'(by omega)
    let H := l[i2]'(by omega)
    have hFG : Attack key Q ∅ F G := hChain i hi
    have hGH : Attack key Q ∅ G H := hAtt_i1_i2
    -- Some variable along the `VarPath` for `G ↝ H` (avoiding `U G`) must lie in `U F`!
    have hexZ : ∃ A ∈ Q, ∃ z ∈ atomVars A,
        VarPath Q (U (i + 1) hi) G A ∧ z ∈ U i (by omega) ∧ z ∉ U (i + 1) hi := by
      by_contra hnone
      push Not at hnone
      have hpathGF : VarPath Q (U i (by omega)) G H := by
        have hstep_ok : ∀ {X Y : Term n},
            VarPath Q (U (i + 1) hi) G X →
            VarStep Q (U (i + 1) hi) X Y →
            VarStep Q (U i (by omega)) X Y := by
          intro X Y hGX ⟨hXQ, hYQ, x, hxX, hxY, hxnUG⟩
          exact ⟨hXQ, hYQ, x, hxX, hxY, fun hxUF => hxnUG (hnone X hXQ x hxX hGX hxUF)⟩
        have hgen : ∀ Y, VarPath Q (U (i + 1) hi) G Y → VarPath Q (U i (by omega)) G Y := by
          intro Y hGY
          induction hGY with
          | refl => exact Relation.ReflTransGen.refl
          | tail hGX hXY ih => exact Relation.ReflTransGen.tail ih (hstep_ok hGX hXY)
        exact hgen H hGH.2.2.2
      have hneFH : F ≠ H := by
        intro heq
        have hidx : i = i2 := nodup_getElem_inj hnodup (by omega) (by omega) heq
        dsimp only [i2] at hidx
        split_ifs at hidx <;> omega
      exact hshort ⟨hFG.1, hGH.2.1, hneFH, hFG.2.2.2.trans hpathGF⟩
    obtain ⟨A, hAQ, z, hzA, hGA, hzUF, hznUG⟩ := hexZ
    exact ⟨F, G, hFG.1, hFG.2.1, hFG.2.2.1, hFG, hnotSub, A, hAQ, z, hzA, hGA,
      Finset.mem_union_right _ hzUF, hznUG⟩
  · -- Subcase 2b: `Attack key Q ∅ l[i] l[i2]` holds!
    by_cases hilt : i + 2 < k
    · exfalso
      have hi2eq : i2 = i + 2 := by simp [i2, hilt]
      let l' := l.take (i + 1) ++ l.drop (i + 2)
      have hl'len : l'.length = k - 1 := by
        simp [l', List.length_take, List.length_drop, hlen]; omega
      have hget : ∀ j : ℕ, (hj : j < k - 1) →
          l'[j]'(by omega) = if hji : j ≤ i then l[j]'(by omega) else l[j + 1]'(by omega) := by
        intro j hj
        dsimp only [l']
        by_cases hji : j ≤ i
        · rw [List.getElem_append_left (by simp [List.length_take, hlen]; omega),
            List.getElem_take, dif_pos hji]
        · rw [List.getElem_append_right (by simp [List.length_take, hlen]; omega),
            List.getElem_drop, dif_neg hji]
          have hlen1 : (l.take (i + 1)).length = i + 1 := by simp [hlen]; omega
          congr 1; omega
      have hl'nodup : l'.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab
        dsimp only at hab
        rw [hget a (by omega), hget b (by omega)] at hab
        apply Fin.ext
        dsimp only
        split_ifs at hab with h1 h2 h2
        · exact nodup_getElem_inj hnodup (by omega) (by omega) hab
        · have := nodup_getElem_inj hnodup (by omega) (by omega) hab; omega
        · have := nodup_getElem_inj hnodup (by omega) (by omega) hab; omega
        · have := nodup_getElem_inj hnodup (by omega) (by omega) hab; omega
      apply hk_min (k - 1) (by omega)
      refine ⟨by omega, l', hl'len, hl'nodup, ?_, ?_, ?_⟩
      · intro A hA
        rcases List.mem_append.mp hA with h1 | h2
        · exact hlQ A (List.mem_of_mem_take h1)
        · exact hlQ A (List.mem_of_mem_drop h2)
      · rw [hget (k - 1 - 1) (by omega), hget 0 (by omega)]
        rw [dif_neg (by omega), dif_pos (Nat.zero_le i)]
        have h1 : l[k - 1 - 1 + 1]'(by omega) = l[k - 1]'(by omega) := by congr 1; omega
        rw [h1]; exact hStrLast
      · intro j hj
        rw [hget j (by omega), hget (j + 1) (by omega)]
        by_cases h1 : j + 1 ≤ i
        · rw [dif_pos (by omega), dif_pos h1]; exact hChain j (by omega)
        · by_cases h2 : j ≤ i
          · have hjeq : j = i := by omega
            rw [dif_pos h2, dif_neg h1]
            have ha : l[j]'(by omega) = l[i]'(by omega) := by congr 1
            have hb : l[j + 1 + 1]'(by omega) = l[i2]'(by omega) := by congr 1; omega
            rw [ha, hb]; exact hshort
          · rw [dif_neg h2, dif_neg h1]; exact hChain (j + 1) (by omega)
    · exfalso
      have hieq : i = k - 2 := by omega
      have hi2eq : i2 = 0 := by simp [i2, hilt]
      have hAtt_km2_0 : Attack key Q ∅ (l[k - 2]'(by omega)) (l[0]'(by omega)) := by
        have ha : l[k - 2]'(by omega) = l[i]'(by omega) := by congr 1; omega
        have hb : l[0]'(by omega) = l[i2]'(by omega) := by congr 1; omega
        rw [ha, hb]; exact hshort
      have hallWeak : ∀ j : ℕ, (hj : j + 1 < k - 1) →
          keyVars key (l[j + 1]'(by omega)) ⊆ V j (by omega) := by
        intro j hj
        by_contra hstrj
        let m := k - 1
        let l' := (List.range m).map (fun t => l[(j + 1 + t) % m]'(by
          have : (j + 1 + t) % m < m := Nat.mod_lt _ (by omega)
          omega))
        have hl'len : l'.length = m := by simp [l']
        have hget' : ∀ t : ℕ, (ht : t < m) →
            l'[t]'(by omega) = l[(j + 1 + t) % m]'(by
              have : (j + 1 + t) % m < m := Nat.mod_lt _ (by omega)
              omega) := by
          intro t _; simp [l']
        have hl'nodup : l'.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          dsimp only at hab
          rw [hget' a (by omega), hget' b (by omega)] at hab
          have hma : (j + 1 + a) % m < m := Nat.mod_lt _ (by omega)
          have hmb : (j + 1 + b) % m < m := Nat.mod_lt _ (by omega)
          have hmod : (j + 1 + a) % m = (j + 1 + b) % m :=
            nodup_getElem_inj hnodup (by omega) (by omega) hab
          apply Fin.ext
          dsimp only
          have h1 : (j + 1 + a) % m = if j + 1 + a < m then j + 1 + a else j + 1 + a - m := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have h2 : (j + 1 + b) % m = if j + 1 + b < m then j + 1 + b else j + 1 + b - m := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hmod
          split_ifs at hmod <;> omega
        apply hk_min m (by omega)
        refine ⟨by omega, l', hl'len, hl'nodup, ?_, ?_, ?_⟩
        · intro A hA
          rcases List.mem_map.mp hA with ⟨t, _, rfl⟩
          exact hlQ _ (List.getElem_mem _)
        · rw [hget' (m - 1) (by omega), hget' 0 (by omega)]
          have hm1 : (j + 1 + (m - 1)) % m < m := Nat.mod_lt _ (by omega)
          have hm0 : (j + 1 + 0) % m < m := Nat.mod_lt _ (by omega)
          have h1 : l[(j + 1 + (m - 1)) % m]'(by omega) = l[j]'(by omega) := by
            congr 1
            have : j + 1 + (m - 1) = j + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : l[(j + 1 + 0) % m]'(by omega) = l[j + 1]'(by omega) := by
            congr 1; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2]
          exact ⟨hChain j (by omega), hstrj⟩
        · intro t ht
          rw [hget' t (by omega), hget' (t + 1) (by omega)]
          let a := (j + 1 + t) % m
          have ha : a < m := Nat.mod_lt _ (by omega)
          have hmt1 : (j + 1 + (t + 1)) % m < m := Nat.mod_lt _ (by omega)
          have hnext : (j + 1 + (t + 1)) % m = (a + 1) % m := by
            dsimp only [a]
            rw [show j + 1 + (t + 1) = j + 1 + t + 1 by omega, Nat.add_mod,
              Nat.add_mod ((j + 1 + t) % m) 1 m, Nat.mod_mod]
          by_cases ha1 : a + 1 < m
          · have h1 : l[(j + 1 + t) % m]'(by omega) = l[a]'(by omega) := rfl
            have h2 : l[(j + 1 + (t + 1)) % m]'(by omega) = l[a + 1]'(by omega) := by
              congr 1; rw [hnext, Nat.mod_eq_of_lt ha1]
            rw [h1, h2]; exact hChain a (by omega)
          · have h1 : l[(j + 1 + t) % m]'(by omega) = l[k - 2]'(by omega) := by
              congr 1; change a = k - 2; omega
            have h2 : l[(j + 1 + (t + 1)) % m]'(by omega) = l[0]'(by omega) := by
              congr 1; rw [hnext, show a + 1 = m by omega, Nat.mod_self]
            rw [h1, h2]; exact hAtt_km2_0
      have hkm2_in_V0 : keyVars key (l[k - 2]'(by omega)) ⊆ V 0 (by omega) := by
        have hstep : ∀ j : ℕ, (hj : j < k - 1) → V j (by omega) ⊆ V 0 (by omega) := by
          intro j
          induction j with
          | zero => intro _; exact Finset.Subset.refl _
          | succ j ih =>
            intro hj
            exact (fdClosure_trans key Q ∅ _ _ (hallWeak j hj)).trans (ih (by omega))
        exact (subset_fdClosure_right key Q ∅ _).trans (hstep (k - 2) (by omega))
      have hnotSub' : ¬ (keyVars key (l[k - 2]'(by omega)) ⊆ V (k - 1) (by omega)) := by
        have h1 : l[k - 2]'(by omega) = l[i]'(by omega) := by congr 1; omega
        have h2 : V (k - 1) (by omega) = V (i + 1) hi := by
          dsimp only [V]; congr 3; omega
        rw [h1, h2]; exact hnotSub
      rw [Finset.not_subset] at hnotSub'
      obtain ⟨z_star, hz_km2, hznV⟩ := hnotSub'
      have hz_V0 : z_star ∈ V 0 (by omega) := hkm2_in_V0 hz_km2
      have hpath0 := fdClosure_varPath_outside key Q ∅ (keyVars key (l[0]'(by omega)))
        (V (k - 1) (by omega)) (Finset.empty_subset _)
        (fun A hAQ hAk => fdClosure_closed key Q ∅ _ hAQ hAk)
        (fun A hAQ => keyVars_subset_atomVars hkey (hwt A hAQ))
        z_star hz_V0 hznV
      have hUV : U (k - 1) (by omega) ⊆ V (k - 1) (by omega) :=
        fdClosure_mono key (Finset.erase_subset _ _) (Finset.Subset.refl _) (Finset.Subset.refl _)
      have hF0Q : l[0]'(by omega) ∈ Q := hlQ _ (List.getElem_mem _)
      have hFkm2Q : l[k - 2]'(by omega) ∈ Q := hlQ _ (List.getElem_mem _)
      have hFkm1Q : l[k - 1]'(by omega) ∈ Q := hlQ _ (List.getElem_mem _)
      have hpath_0_km2 : VarPath Q (U (k - 1) (by omega)) (l[0]'(by omega)) (l[k - 2]'(by omega)) := by
        have hz_atom : z_star ∈ atomVars (l[k - 2]'(by omega)) :=
          keyVars_subset_atomVars hkey (hwt _ hFkm2Q) hz_km2
        rcases hpath0 with hz0 | ⟨A₁, hA₁Q, A₂, hA₂Q, ⟨x, hx0, hxA₁, hxnV⟩, hzA₂, hp⟩
        · exact Relation.ReflTransGen.single ⟨hF0Q, hFkm2Q, z_star,
            keyVars_subset_atomVars hkey (hwt _ hF0Q) hz0, hz_atom, fun h => hznV (hUV h)⟩
        · have h1 : VarPath Q (U (k - 1) (by omega)) (l[0]'(by omega)) A₁ :=
            Relation.ReflTransGen.single ⟨hF0Q, hA₁Q, x,
              keyVars_subset_atomVars hkey (hwt _ hF0Q) hx0, hxA₁, fun h => hxnV (hUV h)⟩
          have h2 : VarPath Q (U (k - 1) (by omega)) A₁ A₂ :=
            varPath_mono (Finset.Subset.refl _) hUV hp
          have h3 : VarPath Q (U (k - 1) (by omega)) A₂ (l[k - 2]'(by omega)) :=
            Relation.ReflTransGen.single ⟨hA₂Q, hFkm2Q, z_star, hzA₂, hz_atom, fun h => hznV (hUV h)⟩
          exact (h1.trans h2).trans h3
      have hne_km1_km2 : l[k - 1]'(by omega) ≠ l[k - 2]'(by omega) := by
        intro heq
        have := nodup_getElem_inj hnodup (by omega) (by omega) heq
        omega
      have hStr2 : StrongAttack key Q ∅ (l[k - 1]'(by omega)) (l[k - 2]'(by omega)) :=
        ⟨⟨hFkm1Q, hFkm2Q, hne_km1_km2, hStrLast.1.2.2.2.trans hpath_0_km2⟩,
          fun hk => hznV (hk hz_km2)⟩
      apply hk_min 2 (by omega)
      refine ⟨le_rfl, [l[k - 2]'(by omega), l[k - 1]'(by omega)], rfl, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_cons, List.mem_singleton]
        exact ⟨hne_km1_km2.symm, List.nodup_singleton _⟩
      · intro A hA
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl <;> assumption
      · simpa using hStr2
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        have h1 : l[k - 2 + 1]'(by omega) = l[k - 1]'(by omega) := by congr 1; omega
        simpa [h1] using hChain (k - 2) (by omega)

end StrongPair

end OMA.CqaPKH3.AttackGraph


/-! ## Part 3: Polynomial-Time Reduction from `MonoUNSAT` to `CertainLang ar key q` -/

namespace OMA.CqaPKH3.MonoReduction

open Computability
open OMA.S_cqa_primary_key_dichotomy
open OMA.R_cqa_primary_key_dichotomy_R1.Query
open OMA.CqaPKH3.PT
open OMA.CqaPKH3.PT.BitstringEncoding
open OMA.CqaPKH3.PT.ComplexityTheory
open OMA.CqaPKH3.PT.PolyTimeLib
open OMA.CqaPKH3.PT.PolyTimeRatLib
open OMA.CqaPKH3.PolyBridge
open OMA.CqaPKH3.AttackGraph

/-! ### 3A. Pairing Functions `enc2` and `enc3` -/

def enc2 (a b : ℕ) : ℕ :=
  if a < b then b * b + a else a * a + a + b

def enc3 (a b c : ℕ) : ℕ :=
  enc2 a (enc2 b c)

lemma enc2_injective {a₁ b₁ a₂ b₂ : ℕ} (h : enc2 a₁ b₁ = enc2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold enc2 at h
  split_ifs at h with h1 h2 h2
  · have hb : b₁ = b₂ := by nlinarith
    exact ⟨by nlinarith, hb⟩
  · exfalso; by_cases hlt : b₁ ≤ a₂ <;> nlinarith
  · exfalso; by_cases hlt : b₂ ≤ a₁ <;> nlinarith
  · have ha : a₁ = a₂ := by nlinarith
    exact ⟨ha, by nlinarith⟩

lemma enc3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (h : enc3 a₁ b₁ c₁ = enc3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ⟨ha, hbc⟩ := enc2_injective h
  have ⟨hb, hc⟩ := enc2_injective hbc
  exact ⟨ha, hb, hc⟩

abbrev compP {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) :=
  isPolyTime_comp (f := f) (g := g) hf hg

abbrev pairCompP {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ]
    {f : α → β} {g : α → γ} {h : β × γ → δ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) (hh : IsPolyTime h) :
    IsPolyTime (fun x => h (f x, g x)) :=
  isPolyTime_comp (f := fun x => (f x, g x)) (g := h) (isPolyTime_pair hf hg) hh

lemma isPolyTime_ltNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) :=
    pairCompP (pairCompP isPolyTime_fst (isPolyTime_const 1) isPolyTime_addNat)
      isPolyTime_snd isPolyTime_leNat
  have heq : (fun p : ℕ × ℕ => decide (p.1 + 1 ≤ p.2)) = (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
    funext ⟨a, b⟩; simp
  rwa [← heq]

lemma isPolyTime_enc2 : IsPolyTime (fun p : ℕ × ℕ => enc2 p.1 p.2) := by
  have hcond : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) := isPolyTime_ltNat
  have ht : IsPolyTime (fun p : ℕ × ℕ => p.2 * p.2 + p.1) :=
    pairCompP (pairCompP isPolyTime_snd isPolyTime_snd isPolyTime_mulNat)
      isPolyTime_fst isPolyTime_addNat
  have hf : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.1 + p.1 + p.2) :=
    pairCompP
      (pairCompP (pairCompP isPolyTime_fst isPolyTime_fst isPolyTime_mulNat)
        isPolyTime_fst isPolyTime_addNat)
      isPolyTime_snd isPolyTime_addNat
  have hite := isPolyTime_ite hcond ht hf
  have heq : (fun p : ℕ × ℕ => if decide (p.1 < p.2) = true then p.2 * p.2 + p.1 else p.1 * p.1 + p.1 + p.2) =
      (fun p : ℕ × ℕ => enc2 p.1 p.2) := by
    funext ⟨a, b⟩; simp [enc2]
  rwa [← heq]

lemma isPolyTime_enc3 : IsPolyTime (fun p : ℕ × (ℕ × ℕ) => enc3 p.1 p.2.1 p.2.2) :=
  pairCompP isPolyTime_fst (compP isPolyTime_snd isPolyTime_enc2) isPolyTime_enc2

/-! ### 3B. `IsPolyTime` Encoders for `encNat`, `encNatList`, `encRawFactList` -/

lemma natBits_eq_encodeNat (m : ℕ) : Nat.bits m = Computability.encodeNat m := by
  have hpos : ∀ p : PosNum, Nat.bits (p : ℕ) = Computability.encodePosNum p := by
    intro p
    induction p with
    | one => rfl
    | bit0 p ih =>
      have hp0 : (p : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp (PosNum.cast_pos p)
      have hcast : ((PosNum.bit0 p : PosNum) : ℕ) = Nat.bit false (p : ℕ) := by
        simp [PosNum.cast_bit0, Nat.bit]; omega
      rw [hcast, Nat.bits_append_bit _ _ (fun h => absurd h hp0), ih]
      rfl
    | bit1 p ih =>
      have hcast : ((PosNum.bit1 p : PosNum) : ℕ) = Nat.bit true (p : ℕ) := by
        simp [PosNum.cast_bit1, Nat.bit]; omega
      rw [hcast, Nat.bits_append_bit _ _ (fun _ => rfl), ih]
      rfl
  cases hm : (m : Num) with
  | zero =>
    have hm0 : m = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hm
      simpa using this
    subst hm0; rfl
  | pos p =>
    have hmp : m = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hm
      simpa using this
    rw [Computability.encodeNat, hm, hmp]
    exact hpos p

lemma isPolyTime_reverseBool : IsPolyTime (fun l : List Bool => l.reverse) := by
  have hstep : IsPolyTime (fun q : (Bool × List Bool) × Bool => [q.2] ++ q.1.2) :=
    pairCompP (compP isPolyTime_snd isPolyTime_singleton)
      (compP isPolyTime_fst isPolyTime_snd) isPolyTime_append
  have hfoldEq : ∀ (l acc : List Bool),
      l.foldl (fun a b => [b] ++ a) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons b bs ih =>
      intro acc
      rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc]
  have hfold := isPolyTime_foldlCtx (α := Bool) (β := List Bool) (γ := Bool)
    (init := fun _ => ([] : List Bool))
    (step := fun q => [q.2] ++ q.1.2)
    (isPolyTime_const []) hstep Polynomial.X (by
      intro a done rem
      change (bitEncode (done.foldl (fun acc b => [b] ++ acc) [])).length ≤ _
      rw [hfoldEq, List.append_nil, bitEncode_listBool_len, List.length_reverse, Polynomial.eval_X]
      have h1 : 3 * done.length ≤ (bitEncode (done ++ rem)).length := by
        rw [bitEncode_listBool_len, List.length_append]; omega
      exact h1.trans (bitEncode_snd_le a (done ++ rem)))
  have hcomp := pairCompP (isPolyTime_const false) (isPolyTime_id (α := List Bool)) hfold
  have heq : (fun l : List Bool => l.foldl (fun a b => [b] ++ a) []) = (fun l : List Bool => l.reverse) := by
    funext l; rw [hfoldEq, List.append_nil]
  simpa only [id_eq, heq] using hcomp

lemma isPolyTime_encNat : IsPolyTime encNat := by
  have hbits : IsPolyTime Nat.bits := by
    have h1 := compP isPolyTime_bitsMSB isPolyTime_reverseBool
    have heq : (fun n : ℕ => (Computability.encodeNat n).reverse.reverse) = Nat.bits := by
      funext n; rw [List.reverse_reverse, natBits_eq_encodeNat]
    rwa [← heq]
  have hfm : IsPolyTime (fun bs : List Bool => bs.flatMap (fun b => [true, b])) := by
    have hbody : IsPolyTime (fun p : List Bool × Bool => [true] ++ [p.2]) :=
      pairCompP (isPolyTime_const [true]) (compP isPolyTime_snd isPolyTime_singleton) isPolyTime_append
    simpa using isPolyTime_flatMapCtx isPolyTime_id hbody
  have h1 : IsPolyTime (fun m : ℕ => (Nat.bits m).flatMap (fun b => [true, b])) :=
    compP hbits hfm
  exact pairCompP h1 (isPolyTime_const [false]) isPolyTime_append

lemma isPolyTime_encNatList : IsPolyTime encNatList := by
  have hbody : IsPolyTime (fun p : List ℕ × ℕ => [true] ++ encNat p.2) :=
    pairCompP (isPolyTime_const [true]) (compP isPolyTime_snd isPolyTime_encNat) isPolyTime_append
  have hfm : IsPolyTime (fun l : List ℕ => l.flatMap (fun m => true :: encNat m)) := by
    simpa using isPolyTime_flatMapCtx isPolyTime_id hbody
  exact pairCompP hfm (isPolyTime_const [false]) isPolyTime_append

abbrev RawFact := ℕ × List ℕ

def encRawFact (f : RawFact) : List Bool :=
  encNat f.1 ++ encNatList f.2

def encRawFactList (l : List RawFact) : List Bool :=
  l.flatMap (fun f => true :: encRawFact f) ++ [false]

lemma encFactList_eq_encRawFactList {n : ℕ} (l : List (Term n)) :
    encFactList l = encRawFactList (l.map (fun u => (u.1.val, u.2))) := by
  simp only [encFactList, encRawFactList, encFact, encRawFact, List.flatMap_map]

lemma isPolyTime_encRawFact : IsPolyTime encRawFact := by
  unfold encRawFact
  exact pairCompP (compP isPolyTime_fst isPolyTime_encNat)
    (compP isPolyTime_snd isPolyTime_encNatList) isPolyTime_append

lemma isPolyTime_encRawFactList : IsPolyTime encRawFactList := by
  have hbody : IsPolyTime (fun p : List RawFact × RawFact => [true] ++ encRawFact p.2) :=
    pairCompP (isPolyTime_const [true]) (compP isPolyTime_snd isPolyTime_encRawFact) isPolyTime_append
  have hfm : IsPolyTime (fun l : List RawFact => l.flatMap (fun f => true :: encRawFact f)) := by
    simpa using isPolyTime_flatMapCtx isPolyTime_id hbody
  exact pairCompP hfm (isPolyTime_const [false]) isPolyTime_append

/-! ### 3C. Monotone CNF and Universal Strong-Pair Reduction -/

/-- A Monotone CNF instance `(varMask, clauses)` with `varMask.length` variables (unary)
so `List.range φ.1.length` is immediately `IsPolyTime` via `isPolyTime_listIndices`.
Each clause `(pol, lits)` is satisfied by `τ` iff `∃ v ∈ lits, τ v ≠ pol`. -/
abbrev MonoCNF := List Bool × List (Bool × List ℕ)

def WellFormedMono (φ : MonoCNF) : Prop :=
  ∀ c ∈ φ.2, c.2 ≠ [] ∧ ∀ v ∈ c.2, v < φ.1.length

def MonoSat (φ : MonoCNF) : Prop :=
  ∃ τ : ℕ → Bool, ∀ c ∈ φ.2, ∃ v ∈ c.2, τ v ≠ c.1

def valOf (VG UG UF : Finset ℕ) (i b v : ℕ) (x : ℕ) : ℕ :=
  enc3 (if x ∈ VG then 0 else i) (if x ∈ UG then 0 else b) (if x ∈ UF then 0 else v)

def clauseFacts {n : ℕ} (VG UG UF : Finset ℕ) (qNonG : List (Term n)) (φ : MonoCNF) : List (Term n) :=
  qNonG.flatMap (fun A =>
    (List.range φ.2.length).flatMap (fun k =>
      let c := φ.2[k]?.getD (false, [])
      c.2.map (fun v =>
        (A.1, A.2.map (valOf VG UG UF (k + 1) (if c.1 then 2 else 1) (v + 1))))))

def varFacts {n : ℕ} (VG UG UF : Finset ℕ) (G : Term n) (φ : MonoCNF) : List (Term n) :=
  (List.range φ.1.length).flatMap (fun v =>
    [(G.1, G.2.map (valOf VG UG UF 0 1 (v + 1))),
     (G.1, G.2.map (valOf VG UG UF 0 2 (v + 1)))])

def buildDB {n : ℕ} (q : List (Term n)) (G : Term n) (VG UG UF : Finset ℕ)
    (φ : MonoCNF) : List (Term n) :=
  clauseFacts VG UG UF (q.filter (fun A => decide (A ≠ G))) φ ++ varFacts VG UG UF G φ

lemma buildDB_wellTyped {n : ℕ} {ar : Fin n → ℕ} {q : List (Term n)}
    (hwt : ∀ A ∈ q, A.2.length = ar A.1) {G : Term n} (hGq : G ∈ q)
    (VG UG UF : Finset ℕ) (φ : MonoCNF) :
    ∀ u ∈ buildDB q G VG UG UF φ, u.2.length = ar u.1 := by
  intro u hu
  rw [buildDB, List.mem_append] at hu
  rcases hu with h1 | h2
  · rw [clauseFacts, List.mem_flatMap] at h1
    obtain ⟨A, hA, h1⟩ := h1
    rw [List.mem_flatMap] at h1
    obtain ⟨k, _, h1⟩ := h1
    rw [List.mem_map] at h1
    obtain ⟨v, _, rfl⟩ := h1
    rw [List.length_map]
    exact hwt A (List.mem_filter.mp hA).1
  · rw [varFacts, List.mem_flatMap] at h2
    obtain ⟨v, _, h2⟩ := h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl <;> (rw [List.length_map]; exact hwt G hGq)

/-- Soundness and Completeness of the Strong-Pair Reduction:
`¬ MonoSat φ ↔ Certain key q (buildDB q G VG UG UF φ).toFinset`. -/
theorem buildDB_certain_iff {n : ℕ} {ar : Fin n → ℕ} {key : Fin n → Finset ℕ}
    (hkey : ∀ R, ∀ i ∈ key R, i < ar R)
    {q : List (Term n)} (hwt : ∀ A ∈ q, A.2.length = ar A.1)
    (hnodup : (q.map Prod.fst).Nodup)
    {F G : Term n} (hSP : IsStrongPair key q.toFinset F G)
    {φ : MonoCNF} (hwf : WellFormedMono φ) :
    ¬ MonoSat φ ↔
      Certain key q
        (buildDB q G
          (fdClosure key q.toFinset ∅ (keyVars key G))
          (fdClosure key (q.toFinset.erase G) ∅ (keyVars key G))
          (fdClosure key (q.toFinset.erase F) ∅ (keyVars key F)) φ).toFinset := by
  classical
  let Q := q.toFinset
  let VG := fdClosure key Q ∅ (keyVars key G)
  let UG := fdClosure key (Q.erase G) ∅ (keyVars key G)
  let UF := fdClosure key (Q.erase F) ∅ (keyVars key F)
  let D := (buildDB q G VG UG UF φ).toFinset
  have hsjf : ∀ A ∈ Q, ∀ B ∈ Q, A.1 = B.1 → A = B := by
    intro A hA B hB heq
    rw [List.mem_toFinset] at hA hB
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
    have hidx : i = j := nodup_getElem_inj hnodup (by simpa using hi) (by simpa using hj) (by simpa using heq)
    subst hidx; rfl
  have hwtQ : ∀ A ∈ Q, A.2.length = ar A.1 := fun A hA => hwt A (List.mem_toFinset.mp hA)
  rcases hSP with ⟨hFQ, hGQ, hneFG, hAttFG, hkeyFnVG, A_hit, hA_hitQ, z_star, hz_A, hPathG, hz_FUF, hznUG⟩
  have hkeyGnUF : ¬ (keyVars key G ⊆ UF) := attack_keyVars_not_subset_U hAttFG
  have hVG_G : atomVars G ⊆ VG :=
    fdClosure_closed key Q ∅ (keyVars key G) hGQ (subset_fdClosure_right key Q ∅ _)
  -- Helper: facts of `buildDB` characterized by relation symbol
  have hmemD_nonG : ∀ A ∈ Q, A ≠ G → ∀ u : Term n, u ∈ D → u.1 = A.1 →
      ∃ k : ℕ, ∃ hk : k < φ.2.length, ∃ v ∈ φ.2[k].2,
        u = (A.1, A.2.map (valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (v + 1))) := by
    intro A hAQ hAG u hu huA
    rw [List.mem_toFinset, buildDB, List.mem_append] at hu
    rcases hu with h1 | h2
    · rw [clauseFacts, List.mem_flatMap] at h1
      obtain ⟨A', hA', h1⟩ := h1
      rw [List.mem_flatMap] at h1
      obtain ⟨k, hk, h1⟩ := h1
      rw [List.mem_range] at hk
      simp only [List.getElem?_eq_getElem hk, Option.getD_some] at h1
      rw [List.mem_map] at h1
      obtain ⟨v, hv, rfl⟩ := h1
      have hAA' : A = A' := hsjf A hAQ A' (List.mem_toFinset.mpr (List.mem_filter.mp hA').1) huA.symm
      subst hAA'
      exact ⟨k, hk, v, hv, rfl⟩
    · rw [varFacts, List.mem_flatMap] at h2
      obtain ⟨v, _, h2⟩ := h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact absurd (hsjf A hAQ G hGQ huA.symm) hAG
      · exact absurd (hsjf A hAQ G hGQ huA.symm) hAG
  have hmemD_G : ∀ u : Term n, u ∈ D → u.1 = G.1 →
      ∃ v < φ.1.length, ∃ b : ℕ, (b = 1 ∨ b = 2) ∧ u = (G.1, G.2.map (valOf VG UG UF 0 b (v + 1))) := by
    intro u hu huG
    rw [List.mem_toFinset, buildDB, List.mem_append] at hu
    rcases hu with h1 | h2
    · rw [clauseFacts, List.mem_flatMap] at h1
      obtain ⟨A', hA', h1⟩ := h1
      rw [List.mem_flatMap] at h1
      obtain ⟨_, _, h1⟩ := h1
      rw [List.mem_map] at h1
      obtain ⟨_, _, rfl⟩ := h1
      have hA'f := List.mem_filter.mp hA'
      have hA'G : A' = G := hsjf A' (List.mem_toFinset.mpr hA'f.1) G hGQ huG
      exact absurd hA'G (of_decide_eq_true hA'f.2)
    · rw [varFacts, List.mem_flatMap] at h2
      obtain ⟨v, hv, h2⟩ := h2
      rw [List.mem_range] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · exact ⟨v, hv, 1, Or.inl rfl, rfl⟩
      · exact ⟨v, hv, 2, Or.inr rfl, rfl⟩
  -- Helper: every atom `A ∈ Q \ {F, G}` is 100% consistent in `D`!
  have hCons_other : ∀ A ∈ Q, A ≠ F → A ≠ G →
      ∀ u ∈ D, ∀ w ∈ D, u.1 = A.1 → KeyEqual key u w → u = w := by
    intro A hAQ hAF hAG u hu w hw huA hke
    obtain ⟨k₁, hk₁, v₁, hv₁, rfl⟩ := hmemD_nonG A hAQ hAG u hu huA
    obtain ⟨k₂, hk₂, v₂, hv₂, rfl⟩ := hmemD_nonG A hAQ hAG w hw (hke.1.symm.trans huA)
    have hkeyEq := (keyEqual_map_iff hkey (hwtQ A hAQ) _ _).mp hke
    rw [map_eq_iff_atomVars]
    intro x hxA
    unfold valOf
    congr 1
    · by_cases h1 : keyVars key A ⊆ VG
      · have hxVG : x ∈ VG := fdClosure_closed key Q ∅ (keyVars key G) hAQ h1 hxA
        simp [hxVG]
      · rw [Finset.not_subset] at h1
        obtain ⟨y, hyk, hynVG⟩ := h1
        have hcomp := (enc3_injective (hkeyEq y hyk)).1
        simp only [hynVG, ↓reduceIte] at hcomp
        simp [hcomp]
    · by_cases h2 : keyVars key A ⊆ UG
      · have hxUG : x ∈ UG := fdClosure_closed key (Q.erase G) ∅ (keyVars key G)
          (Finset.mem_erase.mpr ⟨hAG, hAQ⟩) h2 hxA
        simp [hxUG]
      · rw [Finset.not_subset] at h2
        obtain ⟨y, hyk, hynUG⟩ := h2
        have hcomp := (enc3_injective (hkeyEq y hyk)).2.1
        simp only [hynUG, ↓reduceIte] at hcomp
        simp [hcomp]
    · by_cases h3 : keyVars key A ⊆ UF
      · have hxUF : x ∈ UF := fdClosure_closed key (Q.erase F) ∅ (keyVars key F)
          (Finset.mem_erase.mpr ⟨hAF, hAQ⟩) h3 hxA
        simp [hxUF]
      · rw [Finset.not_subset] at h3
        obtain ⟨y, hyk, hynUF⟩ := h3
        have hcomp := (enc3_injective (hkeyEq y hyk)).2.2
        simp only [hynUF, ↓reduceIte] at hcomp
        simp [hcomp]
  -- Helper: key-equality on `F` means same clause `k`, and on `G` means same variable `v`!
  have hKeyF_iff : ∀ k₁ b₁ v₁ k₂ b₂ v₂,
      KeyEqual key (F.1, F.2.map (valOf VG UG UF (k₁ + 1) b₁ (v₁ + 1)))
        (F.1, F.2.map (valOf VG UG UF (k₂ + 1) b₂ (v₂ + 1))) →
      k₁ = k₂ := by
    intro k₁ b₁ v₁ k₂ b₂ v₂ hke
    rw [Finset.not_subset] at hkeyFnVG
    obtain ⟨y, hyk, hynVG⟩ := hkeyFnVG
    change y ∉ VG at hynVG
    have h1 := (enc3_injective ((keyEqual_map_iff hkey (hwtQ F hFQ) _ _).mp hke y hyk)).1
    simp only [hynVG, ↓reduceIte] at h1
    omega
  have hKeyF_same : ∀ k b v₁ v₂,
      KeyEqual key (F.1, F.2.map (valOf VG UG UF (k + 1) b (v₁ + 1)))
        (F.1, F.2.map (valOf VG UG UF (k + 1) b (v₂ + 1))) := by
    intro k b v₁ v₂
    rw [keyEqual_map_iff hkey (hwtQ F hFQ)]
    intro y hyk
    have hyUF : y ∈ UF := subset_fdClosure_right key (Q.erase F) ∅ (keyVars key F) hyk
    simp [valOf, hyUF]
  have hKeyG_iff : ∀ b₁ v₁ b₂ v₂,
      KeyEqual key (G.1, G.2.map (valOf VG UG UF 0 b₁ (v₁ + 1)))
        (G.1, G.2.map (valOf VG UG UF 0 b₂ (v₂ + 1))) →
      v₁ = v₂ := by
    intro b₁ v₁ b₂ v₂ hke
    rw [Finset.not_subset] at hkeyGnUF
    obtain ⟨y, hyk, hynUF⟩ := hkeyGnUF
    change y ∉ UF at hynUF
    have h3 := (enc3_injective ((keyEqual_map_iff hkey (hwtQ G hGQ) _ _).mp hke y hyk)).2.2
    simp only [hynUF, ↓reduceIte] at h3
    omega
  have hKeyG_same : ∀ b₁ b₂ v,
      KeyEqual key (G.1, G.2.map (valOf VG UG UF 0 b₁ (v + 1)))
        (G.1, G.2.map (valOf VG UG UF 0 b₂ (v + 1))) := by
    intro b₁ b₂ v
    rw [keyEqual_map_iff hkey (hwtQ G hGQ)]
    intro y hyk
    have hyUG : y ∈ UG := subset_fdClosure_right key (Q.erase G) ∅ (keyVars key G) hyk
    simp [valOf, hyUG]
  -- Now prove BOTH directions!
  constructor
  · -- Direction 1: `¬ MonoSat φ → Certain key q D` (proved by contrapositive: `¬ Certain → MonoSat`)
    intro hunsat
    by_contra hnc
    unfold Certain at hnc
    push Not at hnc
    obtain ⟨r, hr, hnosat⟩ := hnc
    -- Extract truth assignment `τ` from `G`-facts in `r`
    have hGpick : ∀ v < φ.1.length, ∃ b : ℕ, (b = 1 ∨ b = 2) ∧
        (G.1, G.2.map (valOf VG UG UF 0 b (v + 1))) ∈ r := by
      intro v hv
      have huD : (G.1, G.2.map (valOf VG UG UF 0 1 (v + 1))) ∈ D := by
        rw [List.mem_toFinset, buildDB, List.mem_append]
        right
        rw [varFacts, List.mem_flatMap]
        exact ⟨v, List.mem_range.mpr hv, by simp⟩
      obtain ⟨w, hwr, huw⟩ := (hr.2 _ huD).exists
      obtain ⟨v', _, b, hb, rfl⟩ := hmemD_G w (hr.1 hwr) huw.1.symm
      have hv_eq : v = v' := hKeyG_iff 1 v b v' huw
      subst hv_eq
      exact ⟨b, hb, hwr⟩
    let τ : ℕ → Bool := fun v =>
      if hv : v < φ.1.length then decide ((hGpick v hv).choose = 2) else false
    apply hunsat
    refine ⟨τ, fun c hc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨hne, hvlt⟩ := hwf φ.2[k] (List.getElem_mem hk)
    obtain ⟨v0, rest0, hv0eq⟩ := List.exists_cons_of_ne_nil hne
    have hv0mem : v0 ∈ φ.2[k].2 := hv0eq ▸ List.mem_cons_self
    have huFD : (F.1, F.2.map (valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (v0 + 1))) ∈ D := by
      rw [List.mem_toFinset, buildDB, List.mem_append]
      left
      rw [clauseFacts, List.mem_flatMap]
      refine ⟨F, List.mem_filter.mpr ⟨List.mem_toFinset.mp hFQ, decide_eq_true hneFG⟩, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨k, List.mem_range.mpr hk, ?_⟩
      simp only [List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.mem_map.mpr ⟨v0, hv0mem, rfl⟩
    obtain ⟨wF, hwFr, huwF⟩ := (hr.2 _ huFD).exists
    obtain ⟨k', hk', vk, hvk_mem, rfl⟩ := hmemD_nonG F hFQ hneFG wF (hr.1 hwFr) huwF.1.symm
    have hkeq : k = k' := hKeyF_iff k _ v0 k' _ vk huwF
    subst hkeq
    refine ⟨vk, hvk_mem, ?_⟩
    intro hτeq
    have hvk_lt : vk < φ.1.length := hvlt vk hvk_mem
    have hspec := (hGpick vk hvk_lt).choose_spec
    have hbeq : (hGpick vk hvk_lt).choose = if φ.2[k].1 then 2 else 1 := by
      have hτdef : τ vk = decide ((hGpick vk hvk_lt).choose = 2) := by simp [τ, hvk_lt]
      rw [hτdef] at hτeq
      rcases hspec.1 with h1 | h2 <;> cases hpol : φ.2[k].1
      · simp [h1]
      · simp [h1, hpol] at hτeq
      · simp [h2, hpol] at hτeq
      · simp [h2]
    -- Build full match `μ := valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (vk + 1)` in `r`!
    apply hnosat
    refine ⟨valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (vk + 1), fun A hAq => ?_⟩
    have hAQ : A ∈ Q := List.mem_toFinset.mpr hAq
    by_cases hAF : A = F
    · rw [hAF]; exact hwFr
    · by_cases hAG : A = G
      · rw [hAG]
        have heqG : (G.1, G.2.map (valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (vk + 1))) =
            (G.1, G.2.map (valOf VG UG UF 0 (hGpick vk hvk_lt).choose (vk + 1))) := by
          rw [map_eq_iff_atomVars]
          intro x hxG
          have hxVG : x ∈ VG := hVG_G hxG
          simp [valOf, hxVG, hbeq]
        rw [heqG]
        exact hspec.2
      · -- `A ∈ Q \ {F, G}`: `A` is consistent in `D`, so every `A`-fact of `D` belongs to `r`!
        have huAD : (A.1, A.2.map (valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1) (vk + 1))) ∈ D := by
          rw [List.mem_toFinset, buildDB, List.mem_append]
          left
          rw [clauseFacts, List.mem_flatMap]
          refine ⟨A, List.mem_filter.mpr ⟨hAq, decide_eq_true hAG⟩, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨k, List.mem_range.mpr hk, ?_⟩
          simp only [List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.mem_map.mpr ⟨vk, hvk_mem, rfl⟩
        obtain ⟨wA, hwAr, huwA⟩ := (hr.2 _ huAD).exists
        have heqA := hCons_other A hAQ hAF hAG _ huAD wA (hr.1 hwAr) rfl huwA
        exact heqA ▸ hwAr
  · -- Direction 2: `Certain key q D → ¬ MonoSat φ` (contrapositive: `MonoSat φ → ¬ Certain`)
    intro hcert ⟨τ, hτ⟩
    -- Pick one satisfying literal `v_k ∈ φ.2[k].2` with `τ v_k ≠ φ.2[k].1` per clause `k`
    have hCpick : ∀ (k : ℕ) (hk : k < φ.2.length), ∃ v ∈ (φ.2[k]'hk).2, τ v ≠ (φ.2[k]'hk).1 :=
      fun k hk => hτ (φ.2[k]'hk) (List.getElem_mem hk)
    let rF : Finset (Term n) :=
      (Finset.range φ.2.length).attach.image (fun ⟨k, hk⟩ =>
        let hk' := Finset.mem_range.mp hk
        (F.1, F.2.map (valOf VG UG UF (k + 1) (if (φ.2[k]'hk').1 then 2 else 1) ((hCpick k hk').choose + 1))))
    let rG : Finset (Term n) :=
      (Finset.range φ.1.length).image (fun v =>
        (G.1, G.2.map (valOf VG UG UF 0 (if τ v then 2 else 1) (v + 1))))
    let rO : Finset (Term n) := D.filter (fun u => u.1 ≠ F.1 ∧ u.1 ≠ G.1)
    let r := rF ∪ (rG ∪ rO)
    -- Verify `IsRepair key D r`
    have hr : IsRepair key D r := by
      rw [repair_iff]
      have hrF_D : rF ⊆ D := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨k, hk⟩, _, rfl⟩
        have hk' := Finset.mem_range.mp hk
        rw [List.mem_toFinset, buildDB, List.mem_append]
        left
        rw [clauseFacts, List.mem_flatMap]
        refine ⟨F, List.mem_filter.mpr ⟨List.mem_toFinset.mp hFQ, decide_eq_true hneFG⟩, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_range.mpr hk', ?_⟩
        simp only [List.getElem?_eq_getElem hk', Option.getD_some]
        exact List.mem_map.mpr ⟨(hCpick k hk').choose, (hCpick k hk').choose_spec.1, rfl⟩
      have hrG_D : rG ⊆ D := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rw [Finset.mem_range] at hv
        rw [List.mem_toFinset, buildDB, List.mem_append]
        right
        rw [varFacts, List.mem_flatMap]
        refine ⟨v, List.mem_range.mpr hv, ?_⟩
        cases τ v <;> simp
      have hrO_D : rO ⊆ D := Finset.filter_subset _ _
      refine ⟨Finset.union_subset hrF_D (Finset.union_subset hrG_D hrO_D), ?_, ?_⟩
      · intro u huD
        by_cases huF : u.1 = F.1
        · obtain ⟨k, hk, v, _, rfl⟩ := hmemD_nonG F hFQ hneFG u huD huF
          refine ⟨(F.1, F.2.map (valOf VG UG UF (k + 1) (if φ.2[k].1 then 2 else 1)
            ((hCpick k hk).choose + 1))), ?_, hKeyF_same k _ v _⟩
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨k, Finset.mem_range.mpr hk⟩, Finset.mem_attach _ _, rfl⟩)
        · by_cases huG : u.1 = G.1
          · obtain ⟨v, hv, b, _, rfl⟩ := hmemD_G u huD huG
            refine ⟨(G.1, G.2.map (valOf VG UG UF 0 (if τ v then 2 else 1) (v + 1))), ?_,
              hKeyG_same b _ v⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨v, Finset.mem_range.mpr hv, rfl⟩))
          · exact ⟨u, Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨huD, huF, huG⟩)), same key u⟩
      · intro u hu w hw hke
        have hFGsym : F.1 ≠ G.1 := fun h => hneFG (hsjf F hFQ G hGQ h)
        rcases Finset.mem_union.mp hu with huF | huGO <;>
          rcases Finset.mem_union.mp hw with hwF | hwGO
        · rcases Finset.mem_image.mp huF with ⟨⟨k₁, hk₁⟩, _, rfl⟩
          rcases Finset.mem_image.mp hwF with ⟨⟨k₂, hk₂⟩, _, rfl⟩
          have heq : k₁ = k₂ := hKeyF_iff k₁ _ _ k₂ _ _ hke
          subst heq; rfl
        · rcases Finset.mem_image.mp huF with ⟨⟨k₁, hk₁⟩, _, rfl⟩
          rcases Finset.mem_union.mp hwGO with hwG | hwO
          · rcases Finset.mem_image.mp hwG with ⟨v₂, _, rfl⟩
            exact absurd hke.1 hFGsym
          · exact absurd hke.1.symm (Finset.mem_filter.mp hwO).2.1
        · rcases Finset.mem_image.mp hwF with ⟨⟨k₂, hk₂⟩, _, rfl⟩
          rcases Finset.mem_union.mp huGO with huG | huO
          · rcases Finset.mem_image.mp huG with ⟨v₁, _, rfl⟩
            exact absurd hke.1.symm hFGsym
          · exact absurd hke.1 (Finset.mem_filter.mp huO).2.1
        · rcases Finset.mem_union.mp huGO with huG | huO <;>
            rcases Finset.mem_union.mp hwGO with hwG | hwO
          · rcases Finset.mem_image.mp huG with ⟨v₁, _, rfl⟩
            rcases Finset.mem_image.mp hwG with ⟨v₂, _, rfl⟩
            have heq : v₁ = v₂ := hKeyG_iff _ v₁ _ v₂ hke
            subst heq; rfl
          · rcases Finset.mem_image.mp huG with ⟨v₁, _, rfl⟩
            exact absurd hke.1.symm (Finset.mem_filter.mp hwO).2.2
          · rcases Finset.mem_image.mp hwG with ⟨v₂, _, rfl⟩
            exact absurd hke.1 (Finset.mem_filter.mp huO).2.2
          · have huD := (Finset.mem_filter.mp huO).1
            have hwD := (Finset.mem_filter.mp hwO).1
            -- Identify atom `A ∈ Q \ {F, G}` of `u`
            have hAex : ∃ A ∈ Q, A ≠ F ∧ A ≠ G ∧ u.1 = A.1 := by
              have huD' := huD
              rw [List.mem_toFinset, buildDB, List.mem_append] at huD'
              rcases huD' with h1 | h2
              · rw [clauseFacts, List.mem_flatMap] at h1
                obtain ⟨A, hA, h1⟩ := h1
                rw [List.mem_flatMap] at h1
                obtain ⟨_, _, h1⟩ := h1
                rw [List.mem_map] at h1
                obtain ⟨_, _, rfl⟩ := h1
                have hAf := List.mem_filter.mp hA
                exact ⟨A, List.mem_toFinset.mpr hAf.1,
                  fun h => (Finset.mem_filter.mp huO).2.1 (by rw [h]),
                  of_decide_eq_true hAf.2, rfl⟩
              · rw [varFacts, List.mem_flatMap] at h2
                obtain ⟨_, _, h2⟩ := h2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl <;> exact absurd rfl (Finset.mem_filter.mp huO).2.2
            obtain ⟨A, hAQ, hAF, hAG, huA⟩ := hAex
            exact hCons_other A hAQ hAF hAG u huD w hwD huA hke
    -- Now `hcert r hr` yields a match `μ` of `q` in `r`: derive a contradiction!
    obtain ⟨μ, hμ⟩ := hcert r hr
    have hμD : ∀ A ∈ Q, (A.1, A.2.map μ) ∈ D := fun A hAQ => hr.1 (hμ A (List.mem_toFinset.mp hAQ))
    -- Extract `k` from `μ(F) ∈ rF` and `v` from `μ(G) ∈ rG`
    have hμF_rF : (F.1, F.2.map μ) ∈ rF := by
      have h1 := hμ F (List.mem_toFinset.mp hFQ)
      rcases Finset.mem_union.mp h1 with hF | hGO
      · exact hF
      · rcases Finset.mem_union.mp hGO with hG | hO
        · rcases Finset.mem_image.mp hG with ⟨_, _, heq⟩
          exact absurd (hsjf F hFQ G hGQ (congrArg Prod.fst heq).symm) hneFG
        · exact absurd rfl (Finset.mem_filter.mp hO).2.1
    rcases Finset.mem_image.mp hμF_rF with ⟨⟨k, hk⟩, _, hμF_eq⟩
    have hk' := Finset.mem_range.mp hk
    let vk := (hCpick k hk').choose
    let bk := if φ.2[k].1 then 2 else 1
    have hμG_rG : (G.1, G.2.map μ) ∈ rG := by
      have h1 := hμ G (List.mem_toFinset.mp hGQ)
      rcases Finset.mem_union.mp h1 with hF | hGO
      · rcases Finset.mem_image.mp hF with ⟨⟨k', hk'⟩, _, heq⟩
        dsimp only at heq
        exact absurd (hsjf F hFQ G hGQ (Prod.mk.inj heq).1) hneFG
      · rcases Finset.mem_union.mp hGO with hG | hO
        · exact hG
        · exact absurd rfl (Finset.mem_filter.mp hO).2.2
    rcases Finset.mem_image.mp hμG_rG with ⟨v, hv, hμG_eq⟩
    -- Helper: for any atom `A ∈ Q`, `μ(A)` is a `valOf i' b' v'` image!
    have hμAtom : ∀ A ∈ Q, ∃ i' b' v' : ℕ,
        (A.1, A.2.map μ) = (A.1, A.2.map (valOf VG UG UF i' b' v')) := by
      intro A hAQ
      by_cases hAG : A = G
      · subst hAG; exact ⟨0, if τ v then 2 else 1, v + 1, hμG_eq.symm⟩
      · obtain ⟨k', hk', v', _, heq⟩ := hmemD_nonG A hAQ hAG _ (hμD A hAQ) rfl
        exact ⟨k' + 1, if φ.2[k'].1 then 2 else 1, v' + 1, heq⟩
    -- Step 1: `comp3` is invariant along `VarPath Q UF F G`, forcing `v = vk`!
    have hComp3Path : ∀ {X : Term n}, VarPath Q UF F X →
        ∀ x ∈ atomVars X, x ∉ UF →
          ∃ a b : ℕ, μ x = enc3 a b (vk + 1) := by
      intro X hpath
      induction hpath with
      | refl =>
        intro x hxF hxnUF
        have h1 := (map_eq_iff_atomVars (valOf VG UG UF (k + 1) bk (vk + 1)) μ).mp hμF_eq x hxF
        rw [← h1]
        exact ⟨if x ∈ VG then 0 else k + 1, if x ∈ UG then 0 else bk, by simp [valOf, hxnUF]⟩
      | @tail X Y hFX hXY ih =>
        rcases hXY with ⟨hXQ, hYQ, w, hwX, hwY, hwnUF⟩
        obtain ⟨a₀, b₀, hw_eq⟩ := ih w hwX hwnUF
        obtain ⟨i', b', v', hY_eq⟩ := hμAtom Y hYQ
        have hwY_eq := (map_eq_iff_atomVars μ (valOf VG UG UF i' b' v')).mp hY_eq w hwY
        rw [hw_eq] at hwY_eq
        have hv'eq : vk + 1 = v' := by
          have := (enc3_injective hwY_eq).2.2
          simpa [valOf, hwnUF] using this
        intro x hxY hxnUF
        have hx_eq := (map_eq_iff_atomVars μ (valOf VG UG UF i' b' v')).mp hY_eq x hxY
        rw [hx_eq, ← hv'eq]
        exact ⟨if x ∈ VG then 0 else i', if x ∈ UG then 0 else b', by simp [valOf, hxnUF]⟩
    have hv_eq_vk : v = vk := by
      obtain ⟨x, hxG, hxnUF⟩ := attack_exists_var_target hAttFG
      obtain ⟨a₀, b₀, hx_eq⟩ := hComp3Path hAttFG.2.2.2 x hxG hxnUF
      have hxG_eq := (map_eq_iff_atomVars (valOf VG UG UF 0 (if τ v then 2 else 1) (v + 1)) μ).mp hμG_eq x hxG
      rw [hx_eq] at hxG_eq
      have h3 := (enc3_injective hxG_eq).2.2
      change x ∉ UF at hxnUF
      simp only [hxnUF, ↓reduceIte] at h3
      omega
    -- Step 2: FD-closure induction on `UF`: every `x ∈ atomVars F ∪ UF` has `comp1`, `comp2` from `(k + 1, bk)`!
    have hComp12_F : ∀ x ∈ atomVars F,
        ∃ c : ℕ, μ x = enc3 (if x ∈ VG then 0 else k + 1) (if x ∈ UG then 0 else bk) c := by
      intro x hxF
      have h1 := (map_eq_iff_atomVars (valOf VG UG UF (k + 1) bk (vk + 1)) μ).mp hμF_eq x hxF
      exact ⟨_, h1.symm⟩
    have hComp12_UF : ∀ x ∈ UF,
        x ∈ UF ∧ ∃ c : ℕ, μ x = enc3 (if x ∈ VG then 0 else k + 1) (if x ∈ UG then 0 else bk) c := by
      apply fdClosure_ind key (Q.erase F) ∅ (keyVars key F)
      · intro x hx; simp at hx
      · intro x hx
        exact ⟨subset_fdClosure_right key (Q.erase F) ∅ (keyVars key F) hx,
          hComp12_F x (keyVars_subset_atomVars hkey (hwtQ F hFQ) hx)⟩
      · intro A hAer ih x hxA
        rcases Finset.mem_erase.mp hAer with ⟨hAF, hAQ⟩
        have hkeyA_UF : keyVars key A ⊆ UF := fun y hy => (ih y hy).1
        have hAG : A ≠ G := fun h => hkeyGnUF (h ▸ hkeyA_UF)
        have hxUF : x ∈ UF := fdClosure_closed key (Q.erase F) ∅ (keyVars key F) hAer hkeyA_UF hxA
        obtain ⟨k', hk', v', _, hA_eq⟩ := hmemD_nonG A hAQ hAG _ (hμD A hAQ) rfl
        let bk' := if φ.2[k'].1 then 2 else 1
        have hcomp1 : (if x ∈ VG then 0 else k' + 1) = (if x ∈ VG then 0 else k + 1) := by
          by_cases h1 : keyVars key A ⊆ VG
          · have hxVG : x ∈ VG := fdClosure_closed key Q ∅ (keyVars key G) hAQ h1 hxA
            simp [hxVG]
          · rw [Finset.not_subset] at h1
            obtain ⟨y, hyk, hynVG⟩ := h1
            obtain ⟨_, c₀, hy_ih⟩ := ih y hyk
            have hy_A := (map_eq_iff_atomVars μ (valOf VG UG UF (k' + 1) bk' (v' + 1))).mp hA_eq y
              (keyVars_subset_atomVars hkey (hwtQ A hAQ) hyk)
            rw [hy_ih] at hy_A
            have h1eq := (enc3_injective hy_A).1
            simp only [hynVG, ↓reduceIte] at h1eq
            simp [h1eq]
        have hcomp2 : (if x ∈ UG then 0 else bk') = (if x ∈ UG then 0 else bk) := by
          by_cases h2 : keyVars key A ⊆ UG
          · have hxUG : x ∈ UG := fdClosure_closed key (Q.erase G) ∅ (keyVars key G)
              (Finset.mem_erase.mpr ⟨hAG, hAQ⟩) h2 hxA
            simp [hxUG]
          · rw [Finset.not_subset] at h2
            obtain ⟨y, hyk, hynUG⟩ := h2
            obtain ⟨_, c₀, hy_ih⟩ := ih y hyk
            have hy_A := (map_eq_iff_atomVars μ (valOf VG UG UF (k' + 1) bk' (v' + 1))).mp hA_eq y
              (keyVars_subset_atomVars hkey (hwtQ A hAQ) hyk)
            rw [hy_ih] at hy_A
            have h2eq := (enc3_injective hy_A).2.1
            simp only [hynUG, ↓reduceIte] at h2eq
            simp [h2eq]
        refine ⟨hxUF, (if x ∈ UF then 0 else v' + 1), ?_⟩
        have hx_A := (map_eq_iff_atomVars μ (valOf VG UG UF (k' + 1) bk' (v' + 1))).mp hA_eq x hxA
        rw [hx_A]
        simp only [valOf, hcomp1, hcomp2]
    -- Step 3: `comp2` is invariant along `VarPath Q UG G A_hit`, contradicting `τ vk ≠ φ.2[k].1` at `z_star`!
    have hComp2Path : ∀ {X : Term n}, VarPath Q UG G X →
        ∀ x ∈ atomVars X, x ∉ UG →
          ∃ a c : ℕ, μ x = enc3 a (if τ v then 2 else 1) c := by
      intro X hpath
      induction hpath with
      | refl =>
        intro x hxG hxnUG
        have h1 := (map_eq_iff_atomVars (valOf VG UG UF 0 (if τ v then 2 else 1) (v + 1)) μ).mp hμG_eq x hxG
        rw [← h1]
        exact ⟨if x ∈ VG then 0 else 0, if x ∈ UF then 0 else v + 1, by simp [valOf, hxnUG]⟩
      | @tail X Y hGX hXY ih =>
        rcases hXY with ⟨hXQ, hYQ, w, hwX, hwY, hwnUG⟩
        obtain ⟨a₀, c₀, hw_eq⟩ := ih w hwX hwnUG
        obtain ⟨i', b', v', hY_eq⟩ := hμAtom Y hYQ
        have hwY_eq := (map_eq_iff_atomVars μ (valOf VG UG UF i' b' v')).mp hY_eq w hwY
        rw [hw_eq] at hwY_eq
        have hb'eq : (if τ v then 2 else 1) = b' := by
          have := (enc3_injective hwY_eq).2.1
          simpa [valOf, hwnUG] using this
        intro x hxY hxnUG
        have hx_eq := (map_eq_iff_atomVars μ (valOf VG UG UF i' b' v')).mp hY_eq x hxY
        rw [hx_eq, ← hb'eq]
        exact ⟨if x ∈ VG then 0 else i', if x ∈ UF then 0 else v', by simp [valOf, hxnUG]⟩
    obtain ⟨a₁, c₁, hz_fromG⟩ := hComp2Path hPathG z_star hz_A hznUG
    have hz_fromF : ∃ c₂ : ℕ,
        μ z_star = enc3 (if z_star ∈ VG then 0 else k + 1) (if z_star ∈ UG then 0 else bk) c₂ := by
      rcases Finset.mem_union.mp hz_FUF with hzF | hzUF
      · exact hComp12_F z_star hzF
      · exact (hComp12_UF z_star hzUF).2
    obtain ⟨c₂, hz_F⟩ := hz_fromF
    rw [hz_fromG] at hz_F
    have h2eq := (enc3_injective hz_F).2.1
    change z_star ∉ UG at hznUG
    simp only [hznUG, ↓reduceIte] at h2eq
    have hτneq : τ vk ≠ φ.2[k].1 := (hCpick k hk').choose_spec.2
    rw [hv_eq_vk] at h2eq
    cases htv : τ vk <;> cases hpol : φ.2[k].1
    · exact hτneq (htv.trans hpol.symm)
    · simp [htv, hpol, bk] at h2eq
    · simp [htv, hpol, bk] at h2eq
    · exact hτneq (htv.trans hpol.symm)

/-! ### 3D. Polynomial-Time Computability of `buildRawDB` -/

def buildRawDB {n : ℕ} (q : List (Term n)) (G : Term n) (VG UG UF : Finset ℕ)
    (φ : MonoCNF) : List RawFact :=
  (q.filter (fun A => decide (A ≠ G))).flatMap (fun A =>
    (List.range φ.2.length).flatMap (fun k =>
      let c := φ.2[k]?.getD (false, [])
      c.2.map (fun v =>
        (A.1.val, A.2.map (valOf VG UG UF (k + 1) (if c.1 then 2 else 1) (v + 1)))))) ++
  (List.range φ.1.length).flatMap (fun v =>
    [(G.1.val, G.2.map (valOf VG UG UF 0 1 (v + 1))),
     (G.1.val, G.2.map (valOf VG UG UF 0 2 (v + 1)))])

lemma buildRawDB_eq {n : ℕ} (q : List (Term n)) (G : Term n) (VG UG UF : Finset ℕ)
    (φ : MonoCNF) :
    (buildDB q G VG UG UF φ).map (fun u => (u.1.val, u.2)) = buildRawDB q G VG UG UF φ := by
  simp only [buildDB, buildRawDB, clauseFacts, varFacts, List.map_append, List.map_flatMap,
    List.map_map, List.map_cons, List.map_nil]
  rfl

lemma isPolyTime_valOf_const (VG UG UF : Finset ℕ) (x : ℕ) :
    IsPolyTime (fun p : ℕ × (ℕ × ℕ) => valOf VG UG UF p.1 p.2.1 p.2.2 x) := by
  have h1 : IsPolyTime (fun p : ℕ × (ℕ × ℕ) => if x ∈ VG then 0 else p.1) := by
    by_cases h : x ∈ VG
    · simp only [h, ↓reduceIte]; exact isPolyTime_const 0
    · simp only [h, ↓reduceIte]; exact isPolyTime_fst
  have h2 : IsPolyTime (fun p : ℕ × (ℕ × ℕ) => if x ∈ UG then 0 else p.2.1) := by
    by_cases h : x ∈ UG
    · simp only [h, ↓reduceIte]; exact isPolyTime_const 0
    · simp only [h, ↓reduceIte]; exact compP isPolyTime_snd isPolyTime_fst
  have h3 : IsPolyTime (fun p : ℕ × (ℕ × ℕ) => if x ∈ UF then 0 else p.2.2) := by
    by_cases h : x ∈ UF
    · simp only [h, ↓reduceIte]; exact isPolyTime_const 0
    · simp only [h, ↓reduceIte]; exact compP isPolyTime_snd isPolyTime_snd
  exact pairCompP h1 (isPolyTime_pair h2 h3) isPolyTime_enc3

lemma isPolyTime_mapValOf_const (VG UG UF : Finset ℕ) (xs : List ℕ) :
    IsPolyTime (fun p : ℕ × (ℕ × ℕ) => xs.map (valOf VG UG UF p.1 p.2.1 p.2.2)) := by
  induction xs with
  | nil => exact isPolyTime_const []
  | cons x xs ih =>
    have hhead : IsPolyTime (fun p : ℕ × (ℕ × ℕ) => [valOf VG UG UF p.1 p.2.1 p.2.2 x]) :=
      compP (isPolyTime_valOf_const VG UG UF x) isPolyTime_singleton
    have h := pairCompP hhead ih isPolyTime_append
    simpa only [List.map_cons, List.singleton_append] using h

lemma isPolyTime_buildRawDB {n : ℕ} (q : List (Term n)) (G : Term n) (VG UG UF : Finset ℕ) :
    IsPolyTime (buildRawDB q G VG UG UF) := by
  have hClauseAtom : ∀ A : Term n,
      IsPolyTime (fun φ : MonoCNF =>
        (List.range φ.2.length).flatMap (fun k =>
          let c := φ.2[k]?.getD (false, [])
          c.2.map (fun v =>
            (A.1.val, A.2.map (valOf VG UG UF (k + 1) (if c.1 then 2 else 1) (v + 1)))))) := by
    intro A
    have hIdx : IsPolyTime (fun φ : MonoCNF => List.range φ.2.length) :=
      isPolyTime_comp (f := Prod.snd) (g := fun xs : List (Bool × List ℕ) => List.range xs.length)
        isPolyTime_snd isPolyTime_listIndices
    have hGetC : IsPolyTime (fun p : MonoCNF × ℕ => p.1.2[p.2]?.getD (false, [])) :=
      pairCompP (compP isPolyTime_fst isPolyTime_snd) isPolyTime_snd (isPolyTime_listGetD (false, []))
    have hLits : IsPolyTime (fun p : MonoCNF × ℕ => (p.1.2[p.2]?.getD (false, [])).2) :=
      compP hGetC isPolyTime_snd
    have hArg1 : IsPolyTime (fun q : (MonoCNF × ℕ) × ℕ => q.1.2 + 1) :=
      pairCompP (compP isPolyTime_fst isPolyTime_snd) (isPolyTime_const 1) isPolyTime_addNat
    have hPol : IsPolyTime (fun q : (MonoCNF × ℕ) × ℕ => (q.1.1.2[q.1.2]?.getD (false, [])).1) :=
      compP (compP isPolyTime_fst hGetC) isPolyTime_fst
    have hArg2 : IsPolyTime (fun q : (MonoCNF × ℕ) × ℕ =>
        if (q.1.1.2[q.1.2]?.getD (false, [])).1 then (2 : ℕ) else 1) :=
      isPolyTime_ite hPol (isPolyTime_const 2) (isPolyTime_const 1)
    have hArg3 : IsPolyTime (fun q : (MonoCNF × ℕ) × ℕ => q.2 + 1) :=
      pairCompP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat
    have hFact : IsPolyTime (fun q : (MonoCNF × ℕ) × ℕ =>
        (A.1.val, A.2.map (valOf VG UG UF (q.1.2 + 1)
          (if (q.1.1.2[q.1.2]?.getD (false, [])).1 then 2 else 1) (q.2 + 1)))) :=
      isPolyTime_pair (isPolyTime_const A.1.val)
        (pairCompP hArg1 (isPolyTime_pair hArg2 hArg3) (isPolyTime_mapValOf_const VG UG UF A.2))
    have hInner := isPolyTime_mapCtx hLits hFact
    exact isPolyTime_flatMapCtx hIdx hInner
  have hClauseList : ∀ qs : List (Term n),
      IsPolyTime (fun φ : MonoCNF =>
        qs.flatMap (fun A =>
          (List.range φ.2.length).flatMap (fun k =>
            let c := φ.2[k]?.getD (false, [])
            c.2.map (fun v =>
              (A.1.val, A.2.map (valOf VG UG UF (k + 1) (if c.1 then 2 else 1) (v + 1))))))) := by
    intro qs
    induction qs with
    | nil => exact isPolyTime_const []
    | cons A qs ih =>
      have h := pairCompP (hClauseAtom A) ih isPolyTime_append
      simpa only [List.flatMap_cons] using h
  have hVarFacts : IsPolyTime (fun φ : MonoCNF =>
      (List.range φ.1.length).flatMap (fun v =>
        [(G.1.val, G.2.map (valOf VG UG UF 0 1 (v + 1))),
         (G.1.val, G.2.map (valOf VG UG UF 0 2 (v + 1)))])) := by
    have hVIdx : IsPolyTime (fun φ : MonoCNF => List.range φ.1.length) :=
      isPolyTime_comp (f := Prod.fst) (g := fun xs : List Bool => List.range xs.length)
        isPolyTime_fst isPolyTime_listIndices
    have hV1 : IsPolyTime (fun p : MonoCNF × ℕ => p.2 + 1) :=
      pairCompP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat
    have hF1 : IsPolyTime (fun p : MonoCNF × ℕ =>
        [(G.1.val, G.2.map (valOf VG UG UF 0 1 (p.2 + 1)))]) :=
      compP
        (isPolyTime_pair (isPolyTime_const G.1.val)
          (pairCompP (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 1) hV1)
            (isPolyTime_mapValOf_const VG UG UF G.2)))
        isPolyTime_singleton
    have hF2 : IsPolyTime (fun p : MonoCNF × ℕ =>
        [(G.1.val, G.2.map (valOf VG UG UF 0 2 (p.2 + 1)))]) :=
      compP
        (isPolyTime_pair (isPolyTime_const G.1.val)
          (pairCompP (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 2) hV1)
            (isPolyTime_mapValOf_const VG UG UF G.2)))
        isPolyTime_singleton
    have hPair : IsPolyTime (fun p : MonoCNF × ℕ =>
        [(G.1.val, G.2.map (valOf VG UG UF 0 1 (p.2 + 1))),
         (G.1.val, G.2.map (valOf VG UG UF 0 2 (p.2 + 1)))]) := by
      have h := pairCompP hF1 hF2 isPolyTime_append
      simpa only [List.singleton_append] using h
    exact isPolyTime_flatMapCtx hVIdx hPair
  unfold buildRawDB
  exact pairCompP (hClauseList (q.filter (fun A => decide (A ≠ G)))) hVarFacts isPolyTime_append

/-! ### 3E. Injectivity of `encFactList` -/

lemma bits_encode_prefix (bs₁ bs₂ r₁ r₂ : List Bool)
    (h : bs₁.flatMap (fun b => [true, b]) ++ false :: r₁ =
         bs₂.flatMap (fun b => [true, b]) ++ false :: r₂) :
    bs₁ = bs₂ ∧ r₁ = r₂ := by
  induction bs₁ generalizing bs₂ with
  | nil =>
    cases bs₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons b₂ bs₂ =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.cons_append,
        List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | cons b₂ bs₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨rfl, rfl⟩ := ih bs₂ hrest
      exact ⟨rfl, rfl⟩

lemma encNat_prefix (m₁ m₂ : ℕ) (r₁ r₂ : List Bool)
    (h : encNat m₁ ++ r₁ = encNat m₂ ++ r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  simp only [encNat, List.append_assoc, List.singleton_append] at h
  obtain ⟨hbits, hr⟩ := bits_encode_prefix m₁.bits m₂.bits r₁ r₂ h
  have hm : m₁ = m₂ := by
    rw [natBits_eq_encodeNat, natBits_eq_encodeNat] at hbits
    have h1 := Computability.decode_encodeNat m₁
    have h2 := Computability.decode_encodeNat m₂
    rw [hbits] at h1
    exact h1.symm.trans h2
  exact ⟨hm, hr⟩

lemma encNatList_prefix (l₁ l₂ : List ℕ) (r₁ r₂ : List Bool)
    (h : encNatList l₁ ++ r₁ = encNatList l₂ ++ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [encNatList, List.flatMap_nil, List.nil_append, List.singleton_append,
        List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | cons y ys =>
      simp only [encNatList, List.flatMap_nil, List.nil_append, List.flatMap_cons,
        List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp only [encNatList, List.flatMap_nil, List.nil_append, List.flatMap_cons,
        List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (by decide)
    | cons y ys =>
      simp only [encNatList, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, hrest⟩ := encNat_prefix x y _ _ h
      obtain ⟨rfl, rfl⟩ := ih ys (by
        simpa only [encNatList, List.append_assoc, List.singleton_append, List.nil_append] using hrest)
      exact ⟨rfl, rfl⟩

lemma encFact_prefix {n : ℕ} (u₁ u₂ : Term n) (r₁ r₂ : List Bool)
    (h : encFact u₁ ++ r₁ = encFact u₂ ++ r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  simp only [encFact, List.append_assoc] at h
  obtain ⟨h1, hrest⟩ := encNat_prefix u₁.1.val u₂.1.val _ _ h
  obtain ⟨h2, hr⟩ := encNatList_prefix u₁.2 u₂.2 r₁ r₂ hrest
  exact ⟨Prod.ext (Fin.ext h1) h2, hr⟩

lemma encFactList_injective {n : ℕ} : Function.Injective (@encFactList n) := by
  intro l₁ l₂ h
  have haux : ∀ (a b : List (Term n)), encFactList a = encFactList b → a = b := by
    intro a
    induction a with
    | nil =>
      intro b hb
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [encFactList, List.flatMap_nil, List.nil_append, List.flatMap_cons,
          List.cons_append, List.cons.injEq] at hb
        exact absurd hb.1 (by decide)
    | cons x xs ih =>
      intro b hb
      cases b with
      | nil =>
        simp only [encFactList, List.flatMap_nil, List.nil_append, List.flatMap_cons,
          List.cons_append, List.cons.injEq] at hb
        exact absurd hb.1 (by decide)
      | cons y ys =>
        simp only [encFactList, List.flatMap_cons, List.cons_append, List.append_assoc,
          List.cons.injEq, true_and] at hb
        obtain ⟨rfl, hrest⟩ := encFact_prefix x y _ _ hb
        exact congrArg (List.cons x) (ih ys hrest)
  exact haux l₁ l₂ h

end OMA.CqaPKH3.MonoReduction


/-! ## Part 4: Micro-Step `FinTM2` Cook-Levin Compiler to `MonoCNF` -/

namespace OMA.CqaPKH3.CookLevin

open Turing Computability
open OMA.S_cqa_primary_key_dichotomy
open OMA.CqaPKH3.PT
open OMA.CqaPKH3.PT.BitstringEncoding
open OMA.CqaPKH3.PT.ComplexityTheory
open OMA.CqaPKH3.PT.PolyTimeLib
open OMA.CqaPKH3.PT.PolyTimeRatLib
open OMA.CqaPKH3.PolyBridge
open OMA.CqaPKH3.MonoReduction

/-! ### 4A. Polynomial-Length Unary List Generator -/

def unaryPow (d : ℕ) (w : List Bool) : List Bool :=
  match d with
  | 0 => [false]
  | d + 1 => w.flatMap (fun _ => unaryPow d w)

lemma unaryPow_length (d : ℕ) (w : List Bool) : (unaryPow d w).length = w.length ^ d := by
  induction d with
  | zero => simp [unaryPow]
  | succ d ih =>
    simp only [unaryPow, List.length_flatMap, ih, List.map_const', List.sum_replicate,
      smul_eq_mul, pow_succ']

lemma isPolyTime_unaryPow (d : ℕ) : IsPolyTime (unaryPow d) := by
  induction d with
  | zero => exact isPolyTime_const [false]
  | succ d ih =>
    exact isPolyTime_flatMapCtx isPolyTime_id (compP isPolyTime_fst ih)

def unaryTerm (c d : ℕ) (w : List Bool) : List Bool :=
  (List.replicate c false).flatMap (fun _ => unaryPow d w)

lemma unaryTerm_length (c d : ℕ) (w : List Bool) :
    (unaryTerm c d w).length = c * w.length ^ d := by
  simp [unaryTerm, List.length_flatMap, unaryPow_length, List.sum_replicate]

lemma isPolyTime_unaryTerm (c d : ℕ) : IsPolyTime (unaryTerm c d) :=
  isPolyTime_flatMapCtx (isPolyTime_const (List.replicate c false))
    (compP isPolyTime_fst (isPolyTime_unaryPow d))

def unaryPolyAux (p : Polynomial ℕ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | k + 1, w => unaryPolyAux p k w ++ unaryTerm (p.coeff k) k w

lemma unaryPolyAux_length (p : Polynomial ℕ) (k : ℕ) (w : List Bool) :
    (unaryPolyAux p k w).length = ∑ i ∈ Finset.range k, p.coeff i * w.length ^ i := by
  induction k with
  | zero => simp [unaryPolyAux]
  | succ k ih =>
    rw [unaryPolyAux, List.length_append, ih, unaryTerm_length, Finset.sum_range_succ]

lemma isPolyTime_unaryPolyAux (p : Polynomial ℕ) (k : ℕ) : IsPolyTime (unaryPolyAux p k) := by
  induction k with
  | zero => exact isPolyTime_const []
  | succ k ih =>
    exact pairCompP ih (isPolyTime_unaryTerm (p.coeff k) k) isPolyTime_append

def unaryPoly (p : Polynomial ℕ) (w : List Bool) : List Bool :=
  unaryPolyAux p (p.natDegree + 1) w

lemma unaryPoly_length (p : Polynomial ℕ) (w : List Bool) :
    (unaryPoly p w).length = p.eval w.length := by
  rw [unaryPoly, unaryPolyAux_length, Polynomial.eval_eq_sum_range]

lemma isPolyTime_unaryPoly (p : Polynomial ℕ) : IsPolyTime (unaryPoly p) :=
  isPolyTime_unaryPolyAux p (p.natDegree + 1)

lemma isPolyTime_evalPoly (p : Polynomial ℕ) : IsPolyTime (fun w : List Bool => p.eval w.length) := by
  have h := compP (isPolyTime_unaryPoly p) (isPolyTime_listLength (α := Bool))
  have heq : (fun w : List Bool => (unaryPoly p w).length) = (fun w : List Bool => p.eval w.length) := by
    funext w; exact unaryPoly_length p w
  rwa [← heq]

lemma isPolyTime_rangePoly (p : Polynomial ℕ) :
    IsPolyTime (fun w : List Bool => List.range (p.eval w.length)) := by
  have h := isPolyTime_comp (f := unaryPoly p) (g := fun xs : List Bool => List.range xs.length)
    (isPolyTime_unaryPoly p) isPolyTime_listIndices
  have heq : (fun w : List Bool => List.range (unaryPoly p w).length) =
      (fun w : List Bool => List.range (p.eval w.length)) := by
    funext w; rw [unaryPoly_length]
  rwa [← heq]

/-! ### 4B. General CNF and Dual-Rail Translation to `MonoCNF` -/

abbrev Lit := ℕ × Bool
abbrev CNF := List Bool × List (List Lit)

def LitSat (α : ℕ → Bool) (l : Lit) : Bool :=
  if l.2 then !α l.1 else α l.1

def CNFSat (ψ : CNF) : Prop :=
  ∃ α : ℕ → Bool, ∀ cl ∈ ψ.2, ∃ l ∈ cl, LitSat α l = true

def WellFormedCNF (ψ : CNF) : Prop :=
  ∀ cl ∈ ψ.2, cl ≠ [] ∧ ∀ l ∈ cl, l.1 < ψ.1.length

def cnfToMono (ψ : CNF) : MonoCNF :=
  (ψ.1 ++ ψ.1,
    (List.range ψ.1.length).flatMap (fun v =>
      [(false, [2 * v, 2 * v + 1]), (true, [2 * v, 2 * v + 1])]) ++
    ψ.2.map (fun cl => (false, cl.map (fun l => if l.2 then 2 * l.1 + 1 else 2 * l.1))))

lemma cnfToMono_wellFormed {ψ : CNF} (hwf : WellFormedCNF ψ) :
    WellFormedMono (cnfToMono ψ) := by
  intro c hc
  simp only [cnfToMono, List.length_append, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc ⊢
  rcases hc with ⟨v, hv, rfl | rfl⟩ | ⟨cl, hcl, rfl⟩
  · refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · obtain ⟨hne, hlt⟩ := hwf cl hcl
    refine ⟨by simp [hne], fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨l, hl, rfl⟩
    have hl' := hlt l hl
    cases l.2 <;> simp <;> omega

lemma cnfToMono_sat_iff {ψ : CNF} (hwf : WellFormedCNF ψ) :
    MonoSat (cnfToMono ψ) ↔ CNFSat ψ := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (2 * v), fun cl hcl => ?_⟩
    have hclM : (false, cl.map (fun l => if l.2 then 2 * l.1 + 1 else 2 * l.1)) ∈ (cnfToMono ψ).2 := by
      simp only [cnfToMono, List.mem_append, List.mem_map]
      exact Or.inr ⟨cl, hcl, rfl⟩
    obtain ⟨m, hm, hτm⟩ := hτ _ hclM
    rcases List.mem_map.mp hm with ⟨l, hl, rfl⟩
    have hlt : l.1 < ψ.1.length := (hwf cl hcl).2 l hl
    have hpos : ∃ x ∈ ([2 * l.1, 2 * l.1 + 1] : List ℕ), τ x ≠ false := by
      apply hτ (false, [2 * l.1, 2 * l.1 + 1])
      simp only [cnfToMono, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨l.1, hlt, by simp⟩
    have hneg : ∃ x ∈ ([2 * l.1, 2 * l.1 + 1] : List ℕ), τ x ≠ true := by
      apply hτ (true, [2 * l.1, 2 * l.1 + 1])
      simp only [cnfToMono, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨l.1, hlt, by simp⟩
    have hdual : τ (2 * l.1 + 1) = !τ (2 * l.1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hpos hneg
      cases h0 : τ (2 * l.1) <;> cases h1 : τ (2 * l.1 + 1) <;> simp_all
    refine ⟨l, hl, ?_⟩
    unfold LitSat
    cases hl2 : l.2
    · simp only [hl2, Bool.false_eq_true, ↓reduceIte] at hτm ⊢
      cases h0 : τ (2 * l.1) <;> simp_all
    · simp only [hl2, ↓reduceIte, hdual] at hτm ⊢
      cases h0 : τ (2 * l.1) <;> simp_all
  · rintro ⟨α, hα⟩
    let τ : ℕ → Bool := fun m => if m % 2 = 0 then α (m / 2) else !α (m / 2)
    refine ⟨τ, fun c hc => ?_⟩
    simp only [cnfToMono, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hc
    rcases hc with ⟨v, _, rfl | rfl⟩ | ⟨cl, hcl, rfl⟩
    · cases hv : α v
      · refine ⟨2 * v + 1, by simp, ?_⟩
        have hdiv : (2 * v + 1) / 2 = v := by omega
        simp [τ, hdiv, hv]
      · refine ⟨2 * v, by simp, ?_⟩
        have hdiv : (2 * v) / 2 = v := by omega
        simp [τ, hdiv, hv]
    · cases hv : α v
      · refine ⟨2 * v, by simp, ?_⟩
        have hdiv : (2 * v) / 2 = v := by omega
        simp [τ, hdiv, hv]
      · refine ⟨2 * v + 1, by simp, ?_⟩
        have hdiv : (2 * v + 1) / 2 = v := by omega
        simp [τ, hdiv, hv]
    · obtain ⟨l, hl, hlsat⟩ := hα cl hcl
      refine ⟨if l.2 then 2 * l.1 + 1 else 2 * l.1, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
      unfold LitSat at hlsat
      cases hl2 : l.2
      · simp only [hl2, Bool.false_eq_true, ↓reduceIte] at hlsat ⊢
        have hdiv : (2 * l.1) / 2 = l.1 := by omega
        simp [τ, hdiv, hlsat]
      · simp only [hl2, ↓reduceIte] at hlsat ⊢
        have hdiv : (2 * l.1 + 1) / 2 = l.1 := by omega
        simp [τ, hdiv, hlsat]

lemma isPolyTime_cnfToMono : IsPolyTime cnfToMono := by
  unfold cnfToMono
  have hMask : IsPolyTime (fun ψ : CNF => ψ.1 ++ ψ.1) :=
    pairCompP isPolyTime_fst isPolyTime_fst isPolyTime_append
  have hVIdx : IsPolyTime (fun ψ : CNF => List.range ψ.1.length) :=
    isPolyTime_comp (f := Prod.fst) (g := fun xs : List Bool => List.range xs.length)
      isPolyTime_fst isPolyTime_listIndices
  have h2v : IsPolyTime (fun p : CNF × ℕ => 2 * p.2) :=
    pairCompP (isPolyTime_const 2) isPolyTime_snd isPolyTime_mulNat
  have h2v1 : IsPolyTime (fun p : CNF × ℕ => 2 * p.2 + 1) :=
    pairCompP h2v (isPolyTime_const 1) isPolyTime_addNat
  have hPairLits : IsPolyTime (fun p : CNF × ℕ => [2 * p.2, 2 * p.2 + 1]) := by
    have h := pairCompP (compP h2v isPolyTime_singleton) (compP h2v1 isPolyTime_singleton) isPolyTime_append
    simpa only [List.singleton_append] using h
  have hConsPair : IsPolyTime (fun p : CNF × ℕ =>
      [(false, [2 * p.2, 2 * p.2 + 1]), (true, [2 * p.2, 2 * p.2 + 1])]) := by
    have h1 := compP (isPolyTime_pair (isPolyTime_const false) hPairLits) isPolyTime_singleton
    have h2 := compP (isPolyTime_pair (isPolyTime_const true) hPairLits) isPolyTime_singleton
    have h := pairCompP h1 h2 isPolyTime_append
    simpa only [List.singleton_append] using h
  have hCons : IsPolyTime (fun ψ : CNF =>
      (List.range ψ.1.length).flatMap (fun v =>
        [(false, [2 * v, 2 * v + 1]), (true, [2 * v, 2 * v + 1])])) :=
    isPolyTime_flatMapCtx hVIdx hConsPair
  have hLitMap : IsPolyTime (fun q : (CNF × List Lit) × Lit =>
      if q.2.2 then 2 * q.2.1 + 1 else 2 * q.2.1) := by
    have h2l : IsPolyTime (fun q : (CNF × List Lit) × Lit => 2 * q.2.1) :=
      pairCompP (isPolyTime_const 2) (compP isPolyTime_snd isPolyTime_fst) isPolyTime_mulNat
    have h2l1 : IsPolyTime (fun q : (CNF × List Lit) × Lit => 2 * q.2.1 + 1) :=
      pairCompP h2l (isPolyTime_const 1) isPolyTime_addNat
    exact isPolyTime_ite (compP isPolyTime_snd isPolyTime_snd) h2l1 h2l
  have hTransClause : IsPolyTime (fun p : CNF × List Lit =>
      (false, p.2.map (fun l => if l.2 then 2 * l.1 + 1 else 2 * l.1))) :=
    isPolyTime_pair (isPolyTime_const false) (isPolyTime_mapCtx isPolyTime_snd hLitMap)
  have hTrans : IsPolyTime (fun ψ : CNF =>
      ψ.2.map (fun cl => (false, cl.map (fun l => if l.2 then 2 * l.1 + 1 else 2 * l.1)))) :=
    isPolyTime_mapCtx isPolyTime_snd hTransClause
  exact isPolyTime_pair hMask (pairCompP hCons hTrans isPolyTime_append)

/-! ### 4C. Generic Finite-Table Tableau Compiler (`MachineSpec → CNF`) -/

structure MachineSpec where
  Q_num : ℕ
  K_num : ℕ
  A_num : ℕ
  q_init : ℕ
  k0 : ℕ
  k1 : ℕ
  a_in_false : ℕ
  a_in_true : ℕ
  a_out_true : ℕ
  polyLc : Polynomial ℕ
  polyTmicro : Polynomial ℕ
  polyS : Polynomial ℕ
  ctrlPairs : List (ℕ × ℕ)
  stkPairs : List (ℕ × (ℕ × ℕ))
  nonK0Stacks : List ℕ
  ctrlNoRead : List (ℕ × ℕ)
  ctrlRead : List (ℕ × (ℕ × (ℕ × ℕ)))
  stkStay : List (ℕ × ℕ)
  stkPop : List (ℕ × ℕ)
  stkPush : List (ℕ × (ℕ × ℕ))

def vCtrl (Q_num t q : ℕ) : ℕ := t * Q_num + q

def vStk (T1 Q_num K_num S1 A_num t k p a : ℕ) : ℕ :=
  T1 * Q_num + (((t * K_num + k) * S1 + p) * A_num + a)

lemma lin2_inj {B x₁ y₁ x₂ y₂ : ℕ} (h : x₁ * B + y₁ = x₂ * B + y₂)
    (hy₁ : y₁ < B) (hy₂ : y₂ < B) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨hx, by subst hx; omega⟩

lemma vCtrl_lt {T1 Q_num t q : ℕ} (ht : t < T1) (hq : q < Q_num) :
    vCtrl Q_num t q < T1 * Q_num := by
  unfold vCtrl
  nlinarith

lemma vStk_lt {T1 Q_num K_num S1 A_num t k p a : ℕ}
    (ht : t < T1) (hk : k < K_num) (hp : p < S1) (ha : a < A_num) :
    vStk T1 Q_num K_num S1 A_num t k p a < T1 * Q_num + T1 * K_num * S1 * A_num := by
  unfold vStk
  have h1 : t * K_num + k < T1 * K_num := by nlinarith
  have h2 : (t * K_num + k) * S1 + p < T1 * K_num * S1 := by nlinarith
  have h3 : ((t * K_num + k) * S1 + p) * A_num + a < T1 * K_num * S1 * A_num := by nlinarith
  omega

lemma vCtrl_ne_vStk {T1 Q_num K_num S1 A_num t₁ q₁ t₂ k₂ p₂ a₂ : ℕ}
    (ht : t₁ < T1) (hq : q₁ < Q_num) :
    vCtrl Q_num t₁ q₁ ≠ vStk T1 Q_num K_num S1 A_num t₂ k₂ p₂ a₂ := by
  have h1 := vCtrl_lt (T1 := T1) ht hq
  unfold vStk
  omega

lemma vCtrl_inj {Q_num t₁ q₁ t₂ q₂ : ℕ} (hq₁ : q₁ < Q_num) (hq₂ : q₂ < Q_num)
    (h : vCtrl Q_num t₁ q₁ = vCtrl Q_num t₂ q₂) : t₁ = t₂ ∧ q₁ = q₂ :=
  lin2_inj h hq₁ hq₂

lemma vStk_inj {T1 Q_num K_num S1 A_num t₁ k₁ p₁ a₁ t₂ k₂ p₂ a₂ : ℕ}
    (hk₁ : k₁ < K_num) (hk₂ : k₂ < K_num) (hp₁ : p₁ < S1) (hp₂ : p₂ < S1)
    (ha₁ : a₁ < A_num) (ha₂ : a₂ < A_num)
    (h : vStk T1 Q_num K_num S1 A_num t₁ k₁ p₁ a₁ = vStk T1 Q_num K_num S1 A_num t₂ k₂ p₂ a₂) :
    t₁ = t₂ ∧ k₁ = k₂ ∧ p₁ = p₂ ∧ a₁ = a₂ := by
  unfold vStk at h
  have h0 : ((t₁ * K_num + k₁) * S1 + p₁) * A_num + a₁ =
      ((t₂ * K_num + k₂) * S1 + p₂) * A_num + a₂ := by omega
  obtain ⟨h1, rfl⟩ := lin2_inj h0 ha₁ ha₂
  obtain ⟨h2, rfl⟩ := lin2_inj h1 hp₁ hp₂
  obtain ⟨rfl, rfl⟩ := lin2_inj h2 hk₁ hk₂
  exact ⟨rfl, rfl, rfl, rfl⟩

noncomputable def polyNumVars (spec : MachineSpec) : Polynomial ℕ :=
  (spec.polyTmicro + Polynomial.C 1) * Polynomial.C spec.Q_num +
    (spec.polyTmicro + Polynomial.C 1) * Polynomial.C spec.K_num *
      (spec.polyS + Polynomial.C 1) * Polynomial.C spec.A_num

lemma polyNumVars_eval (spec : MachineSpec) (n : ℕ) :
    (polyNumVars spec).eval n =
      (spec.polyTmicro.eval n + 1) * spec.Q_num +
      (spec.polyTmicro.eval n + 1) * spec.K_num * (spec.polyS.eval n + 1) * spec.A_num := by
  simp [polyNumVars]

noncomputable def compileSpec (spec : MachineSpec) (w : List Bool) : CNF :=
  let T_micro := spec.polyTmicro.eval w.length
  let T1 := T_micro + 1
  let S := spec.polyS.eval w.length
  let S1 := S + 1
  let L_c := spec.polyLc.eval w.length
  let N_in := 2 * w.length + 1 + L_c
  let vc := vCtrl spec.Q_num
  let vs := vStk T1 spec.Q_num spec.K_num S1 spec.A_num
  -- 1. Initial control state
  let clInitCtrl : List (List Lit) := [[(vc 0 spec.q_init, false)]]
  -- 2. Initial non-k0 stacks all empty
  let clInitNonK0 : List (List Lit) :=
    spec.nonK0Stacks.flatMap (fun k =>
      (List.range S1).map (fun p => [(vs 0 k p 0, false)]))
  -- 3. Initial k0 prefix encoding w + delimiter false
  let clInitW : List (List Lit) :=
    [(vs 0 spec.k0 (2 * w.length) spec.a_in_false, false)] ::
    (List.range w.length).flatMap (fun i =>
      [[(vs 0 spec.k0 (2 * i) spec.a_in_true, false)],
       [(vs 0 spec.k0 (2 * i + 1) (if w[i]?.getD false then spec.a_in_true else spec.a_in_false), false)]])
  -- 4. Initial k0 certificate region (choice + monotonicity of blank)
  let clInitCert : List (List Lit) :=
    (List.range L_c).flatMap (fun j =>
      let p := 2 * w.length + 1 + j
      [[(vs 0 spec.k0 p 0, false), (vs 0 spec.k0 p spec.a_in_false, false), (vs 0 spec.k0 p spec.a_in_true, false)],
       [(vs 0 spec.k0 p 0, true), (vs 0 spec.k0 (p + 1) 0, false)]])
  -- 5. Initial k0 tail [N_in .. S] all blank
  let clInitTail : List (List Lit) :=
    (List.range (T_micro + 2)).map (fun j => [(vs 0 spec.k0 (N_in + j) 0, false)])
  -- 6. At-most-one for ctrl and stk at every t ∈ 0..T_micro
  let clAmoCtrl : List (List Lit) :=
    (List.range T1).flatMap (fun t =>
      spec.ctrlPairs.map (fun qq => [(vc t qq.1, true), (vc t qq.2, true)]))
  let clAmoStk : List (List Lit) :=
    (List.range T1).flatMap (fun t =>
      (List.range S1).flatMap (fun p =>
        spec.stkPairs.map (fun kaa => [(vs t kaa.1 p kaa.2.1, true), (vs t kaa.1 p kaa.2.2, true)])))
  -- 7. Control transitions
  let clCtrlNoRead : List (List Lit) :=
    (List.range T_micro).flatMap (fun t =>
      spec.ctrlNoRead.map (fun qq => [(vc t qq.1, true), (vc (t + 1) qq.2, false)]))
  let clCtrlRead : List (List Lit) :=
    (List.range T_micro).flatMap (fun t =>
      spec.ctrlRead.map (fun qkaq =>
        [(vc t qkaq.1, true), (vs t qkaq.2.1 0 qkaq.2.2.1, true), (vc (t + 1) qkaq.2.2.2, false)]))
  -- 8. Stack transitions (STAY, POP, PUSH)
  let clStay : List (List Lit) :=
    (List.range T_micro).flatMap (fun t =>
      (List.range S1).flatMap (fun p =>
        spec.stkStay.flatMap (fun qk =>
          (List.range spec.A_num).map (fun a =>
            [(vc t qk.1, true), (vs t qk.2 p a, true), (vs (t + 1) qk.2 p a, false)]))))
  let clPop : List (List Lit) :=
    (List.range T_micro).flatMap (fun t =>
      spec.stkPop.flatMap (fun qk =>
        [(vc t qk.1, true), (vs (t + 1) qk.2 S 0, false)] ::
        (List.range S).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vc t qk.1, true), (vs t qk.2 (p + 1) a, true), (vs (t + 1) qk.2 p a, false)]))))
  let clPush : List (List Lit) :=
    (List.range T_micro).flatMap (fun t =>
      spec.stkPush.flatMap (fun qka =>
        [(vc t qka.1, true), (vs (t + 1) qka.2.1 0 qka.2.2, false)] ::
        (List.range S).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vc t qka.1, true), (vs t qka.2.1 p a, true), (vs (t + 1) qka.2.1 (p + 1) a, false)]))))
  -- 9. Acceptance at t = T_micro
  let clAcc : List (List Lit) := [[(vs T_micro spec.k1 0 spec.a_out_true, false)]]
  (unaryPoly (polyNumVars spec) w,
    clInitCtrl ++ clInitNonK0 ++ clInitW ++ clInitCert ++ clInitTail ++
    clAmoCtrl ++ clAmoStk ++ clCtrlNoRead ++ clCtrlRead ++ clStay ++ clPop ++ clPush ++ clAcc)

lemma isPolyTime_vCtrl_of {α : Type} [BitstringEncoding α] (Q_num : ℕ)
    {ft fq : α → ℕ} (ht : IsPolyTime ft) (hq : IsPolyTime fq) :
    IsPolyTime (fun x => vCtrl Q_num (ft x) (fq x)) := by
  unfold vCtrl
  exact pairCompP (pairCompP ht (isPolyTime_const Q_num) isPolyTime_mulNat) hq isPolyTime_addNat

lemma isPolyTime_vStk_of {α : Type} [BitstringEncoding α] (Q_num K_num A_num : ℕ)
    {fT1 fS1 ft fk fp fa : α → ℕ}
    (hT1 : IsPolyTime fT1) (hS1 : IsPolyTime fS1)
    (ht : IsPolyTime ft) (hk : IsPolyTime fk) (hp : IsPolyTime fp) (ha : IsPolyTime fa) :
    IsPolyTime (fun x => vStk (fT1 x) Q_num K_num (fS1 x) A_num (ft x) (fk x) (fp x) (fa x)) := by
  unfold vStk
  have h0 := pairCompP hT1 (isPolyTime_const Q_num) isPolyTime_mulNat
  have h1 := pairCompP (pairCompP ht (isPolyTime_const K_num) isPolyTime_mulNat) hk isPolyTime_addNat
  have h2 := pairCompP (pairCompP h1 hS1 isPolyTime_mulNat) hp isPolyTime_addNat
  have h3 := pairCompP (pairCompP h2 (isPolyTime_const A_num) isPolyTime_mulNat) ha isPolyTime_addNat
  exact pairCompP h0 h3 isPolyTime_addNat

lemma isPolyTime_litList2 {α : Type} [BitstringEncoding α]
    {f1 f2 : α → Lit} (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) :
    IsPolyTime (fun x => [f1 x, f2 x]) := by
  have h := pairCompP (compP h1 isPolyTime_singleton) (compP h2 isPolyTime_singleton) isPolyTime_append
  simpa only [List.singleton_append] using h

lemma isPolyTime_litList3 {α : Type} [BitstringEncoding α]
    {f1 f2 f3 : α → Lit} (h1 : IsPolyTime f1) (h2 : IsPolyTime f2) (h3 : IsPolyTime f3) :
    IsPolyTime (fun x => [f1 x, f2 x, f3 x]) := by
  have h := pairCompP (compP h1 isPolyTime_singleton) (isPolyTime_litList2 h2 h3) isPolyTime_append
  simpa only [List.singleton_append] using h

lemma isPolyTime_compileSpec (spec : MachineSpec) : IsPolyTime (compileSpec spec) := by
  have hTmicro : IsPolyTime (fun w : List Bool => spec.polyTmicro.eval w.length) :=
    isPolyTime_evalPoly spec.polyTmicro
  have hT1 : IsPolyTime (fun w : List Bool => spec.polyTmicro.eval w.length + 1) :=
    pairCompP hTmicro (isPolyTime_const 1) isPolyTime_addNat
  have hS : IsPolyTime (fun w : List Bool => spec.polyS.eval w.length) :=
    isPolyTime_evalPoly spec.polyS
  have hS1 : IsPolyTime (fun w : List Bool => spec.polyS.eval w.length + 1) :=
    pairCompP hS (isPolyTime_const 1) isPolyTime_addNat
  have hLc : IsPolyTime (fun w : List Bool => spec.polyLc.eval w.length) :=
    isPolyTime_evalPoly spec.polyLc
  have hWlen : IsPolyTime (fun w : List Bool => w.length) := isPolyTime_listLength
  have h2W : IsPolyTime (fun w : List Bool => 2 * w.length) :=
    pairCompP (isPolyTime_const 2) hWlen isPolyTime_mulNat
  have h2W1 : IsPolyTime (fun w : List Bool => 2 * w.length + 1) :=
    pairCompP h2W (isPolyTime_const 1) isPolyTime_addNat
  have hNin : IsPolyTime (fun w : List Bool => 2 * w.length + 1 + spec.polyLc.eval w.length) :=
    pairCompP h2W1 hLc isPolyTime_addNat
  have hRangeTmicro : IsPolyTime (fun w : List Bool => List.range (spec.polyTmicro.eval w.length)) :=
    isPolyTime_rangePoly spec.polyTmicro
  have hRangeT1 : IsPolyTime (fun w : List Bool => List.range (spec.polyTmicro.eval w.length + 1)) := by
    have h := isPolyTime_rangePoly (spec.polyTmicro + Polynomial.C 1)
    have heq : (fun w : List Bool => List.range ((spec.polyTmicro + Polynomial.C 1).eval w.length)) =
        (fun w : List Bool => List.range (spec.polyTmicro.eval w.length + 1)) := by
      funext w; simp
    rwa [← heq]
  have hRangeT2 : IsPolyTime (fun w : List Bool => List.range (spec.polyTmicro.eval w.length + 2)) := by
    have h := isPolyTime_rangePoly (spec.polyTmicro + Polynomial.C 2)
    have heq : (fun w : List Bool => List.range ((spec.polyTmicro + Polynomial.C 2).eval w.length)) =
        (fun w : List Bool => List.range (spec.polyTmicro.eval w.length + 2)) := by
      funext w; simp
    rwa [← heq]
  have hRangeS : IsPolyTime (fun w : List Bool => List.range (spec.polyS.eval w.length)) :=
    isPolyTime_rangePoly spec.polyS
  have hRangeS1 : IsPolyTime (fun w : List Bool => List.range (spec.polyS.eval w.length + 1)) := by
    have h := isPolyTime_rangePoly (spec.polyS + Polynomial.C 1)
    have heq : (fun w : List Bool => List.range ((spec.polyS + Polynomial.C 1).eval w.length)) =
        (fun w : List Bool => List.range (spec.polyS.eval w.length + 1)) := by
      funext w; simp
    rwa [← heq]
  have hRangeLc : IsPolyTime (fun w : List Bool => List.range (spec.polyLc.eval w.length)) :=
    isPolyTime_rangePoly spec.polyLc
  -- 1. clInitCtrl
  have h1 : IsPolyTime (fun _ : List Bool => ([[(vCtrl spec.Q_num 0 spec.q_init, false)]] : List (List Lit))) :=
    isPolyTime_const _
  -- 2. clInitNonK0
  have h2 : IsPolyTime (fun w : List Bool =>
      spec.nonK0Stacks.flatMap (fun k =>
        (List.range (spec.polyS.eval w.length + 1)).map (fun p =>
          [(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval w.length + 1) spec.A_num 0 k p 0, false)]))) := by
    have hInner := isPolyTime_mapCtx (compP isPolyTime_fst hRangeS1)
      (compP (isPolyTime_pair
        (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP (compP isPolyTime_fst isPolyTime_fst) hT1)
          (compP (compP isPolyTime_fst isPolyTime_fst) hS1)
          (isPolyTime_const 0)
          (compP isPolyTime_fst isPolyTime_snd)
          isPolyTime_snd
          (isPolyTime_const 0))
        (isPolyTime_const false)) isPolyTime_singleton)
    exact isPolyTime_flatMapCtx (isPolyTime_const spec.nonK0Stacks) hInner
  -- 3. clInitW
  have h3 : IsPolyTime (fun w : List Bool =>
      [(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval w.length + 1) spec.A_num 0 spec.k0 (2 * w.length) spec.a_in_false, false)] ::
      (List.range w.length).flatMap (fun i =>
        [[(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval w.length + 1) spec.A_num 0 spec.k0 (2 * i) spec.a_in_true, false)],
         [(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval w.length + 1) spec.A_num 0 spec.k0 (2 * i + 1)
            (if w[i]?.getD false then spec.a_in_true else spec.a_in_false), false)]])) := by
    have h2i : IsPolyTime (fun p : List Bool × ℕ => 2 * p.2) :=
      pairCompP (isPolyTime_const 2) isPolyTime_snd isPolyTime_mulNat
    have h2i1 : IsPolyTime (fun p : List Bool × ℕ => 2 * p.2 + 1) :=
      pairCompP h2i (isPolyTime_const 1) isPolyTime_addNat
    have hwi : IsPolyTime (fun p : List Bool × ℕ => p.1[p.2]?.getD false) :=
      isPolyTime_listGetD false
    have hsym : IsPolyTime (fun p : List Bool × ℕ =>
        if p.1[p.2]?.getD false then spec.a_in_true else spec.a_in_false) :=
      isPolyTime_ite hwi (isPolyTime_const spec.a_in_true) (isPolyTime_const spec.a_in_false)
    have hA := compP (isPolyTime_pair
      (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP isPolyTime_fst hT1) (compP isPolyTime_fst hS1)
        (isPolyTime_const 0) (isPolyTime_const spec.k0) h2i (isPolyTime_const spec.a_in_true))
      (isPolyTime_const false)) isPolyTime_singleton
    have hB := compP (isPolyTime_pair
      (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP isPolyTime_fst hT1) (compP isPolyTime_fst hS1)
        (isPolyTime_const 0) (isPolyTime_const spec.k0) h2i1 hsym)
      (isPolyTime_const false)) isPolyTime_singleton
    have hAB : IsPolyTime (fun p : List Bool × ℕ =>
        [[(vStk (spec.polyTmicro.eval p.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval p.1.length + 1) spec.A_num 0 spec.k0 (2 * p.2) spec.a_in_true, false)],
         [(vStk (spec.polyTmicro.eval p.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval p.1.length + 1) spec.A_num 0 spec.k0 (2 * p.2 + 1)
            (if p.1[p.2]?.getD false then spec.a_in_true else spec.a_in_false), false)]]) := by
      have h := pairCompP (compP hA isPolyTime_singleton) (compP hB isPolyTime_singleton) isPolyTime_append
      simpa only [List.singleton_append] using h
    have hPart1 := isPolyTime_flatMapCtx isPolyTime_listIndices hAB
    have hPart2 := compP (compP (isPolyTime_pair
      (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num hT1 hS1
        (isPolyTime_const 0) (isPolyTime_const spec.k0) h2W (isPolyTime_const spec.a_in_false))
      (isPolyTime_const false)) isPolyTime_singleton) isPolyTime_singleton
    have h := pairCompP hPart2 hPart1 isPolyTime_append
    simpa only [List.singleton_append] using h
  -- 4. clInitCert
  have h4 : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyLc.eval w.length)).flatMap (fun j =>
        let p := 2 * w.length + 1 + j
        let vs := vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval w.length + 1) spec.A_num
        [[(vs 0 spec.k0 p 0, false), (vs 0 spec.k0 p spec.a_in_false, false), (vs 0 spec.k0 p spec.a_in_true, false)],
         [(vs 0 spec.k0 p 0, true), (vs 0 spec.k0 (p + 1) 0, false)]])) := by
    have hp : IsPolyTime (fun q : List Bool × ℕ => 2 * q.1.length + 1 + q.2) :=
      pairCompP (compP isPolyTime_fst h2W1) isPolyTime_snd isPolyTime_addNat
    have hp1 : IsPolyTime (fun q : List Bool × ℕ => 2 * q.1.length + 1 + q.2 + 1) :=
      pairCompP hp (isPolyTime_const 1) isPolyTime_addNat
    have hmk := fun (fp fa : List Bool × ℕ → ℕ) (hfp : IsPolyTime fp) (hfa : IsPolyTime fa) (b : Bool) =>
      isPolyTime_pair
        (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP isPolyTime_fst hT1) (compP isPolyTime_fst hS1)
          (isPolyTime_const 0) (isPolyTime_const spec.k0) hfp hfa)
        (isPolyTime_const b)
    have hC1 := isPolyTime_litList3
      (hmk _ _ hp (isPolyTime_const 0) false)
      (hmk _ _ hp (isPolyTime_const spec.a_in_false) false)
      (hmk _ _ hp (isPolyTime_const spec.a_in_true) false)
    have hC2 := isPolyTime_litList2
      (hmk _ _ hp (isPolyTime_const 0) true)
      (hmk _ _ hp1 (isPolyTime_const 0) false)
    have hPair := pairCompP (compP hC1 isPolyTime_singleton) (compP hC2 isPolyTime_singleton) isPolyTime_append
    have hPair' : IsPolyTime (fun q : List Bool × ℕ =>
        let p := 2 * q.1.length + 1 + q.2
        let vs := vStk (spec.polyTmicro.eval q.1.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval q.1.length + 1) spec.A_num
        [[(vs 0 spec.k0 p 0, false), (vs 0 spec.k0 p spec.a_in_false, false), (vs 0 spec.k0 p spec.a_in_true, false)],
         [(vs 0 spec.k0 p 0, true), (vs 0 spec.k0 (p + 1) 0, false)]]) := by
      simpa only [List.singleton_append] using hPair
    exact isPolyTime_flatMapCtx hRangeLc hPair'
  -- 5. clInitTail
  have h5 : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length + 2)).map (fun j =>
        [(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval w.length + 1) spec.A_num 0 spec.k0
          (2 * w.length + 1 + spec.polyLc.eval w.length + j) 0, false)])) := by
    have hp : IsPolyTime (fun q : List Bool × ℕ => 2 * q.1.length + 1 + spec.polyLc.eval q.1.length + q.2) :=
      pairCompP (compP isPolyTime_fst hNin) isPolyTime_snd isPolyTime_addNat
    exact isPolyTime_mapCtx hRangeT2 (compP (isPolyTime_pair
      (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP isPolyTime_fst hT1) (compP isPolyTime_fst hS1)
        (isPolyTime_const 0) (isPolyTime_const spec.k0) hp (isPolyTime_const 0))
      (isPolyTime_const false)) isPolyTime_singleton)
  -- 6a. clAmoCtrl
  have h6a : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length + 1)).flatMap (fun t =>
        spec.ctrlPairs.map (fun qq =>
          [(vCtrl spec.Q_num t qq.1, true), (vCtrl spec.Q_num t qq.2, true)]))) := by
    have hInner := isPolyTime_mapCtx (isPolyTime_const (α := List Bool × ℕ) spec.ctrlPairs)
      (isPolyTime_litList2
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num (compP isPolyTime_fst isPolyTime_snd)
          (compP isPolyTime_snd isPolyTime_fst)) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num (compP isPolyTime_fst isPolyTime_snd)
          (compP isPolyTime_snd isPolyTime_snd)) (isPolyTime_const true)))
    exact isPolyTime_flatMapCtx hRangeT1 hInner
  -- 6b. clAmoStk
  have h6b : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length + 1)).flatMap (fun t =>
        (List.range (spec.polyS.eval w.length + 1)).flatMap (fun p =>
          spec.stkPairs.map (fun kaa =>
            [(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval w.length + 1) spec.A_num t kaa.1 p kaa.2.1, true),
             (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval w.length + 1) spec.A_num t kaa.1 p kaa.2.2, true)])))) := by
    let ctxTy := ((List Bool × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))
    have hW : IsPolyTime (fun x : ctxTy => x.1.1.1) := compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst
    have hT : IsPolyTime (fun x : ctxTy => x.1.1.2) := compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hP : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
    have hK : IsPolyTime (fun x : ctxTy => x.2.1) := compP isPolyTime_snd isPolyTime_fst
    have hA1 : IsPolyTime (fun x : ctxTy => x.2.2.1) := compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hA2 : IsPolyTime (fun x : ctxTy => x.2.2.2) := compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_snd
    have hL := isPolyTime_litList2
      (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP hW hT1) (compP hW hS1) hT hK hP hA1) (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP hW hT1) (compP hW hS1) hT hK hP hA2) (isPolyTime_const true))
    exact isPolyTime_flatMapCtx hRangeT1
      (isPolyTime_flatMapCtx (compP isPolyTime_fst hRangeS1)
        (isPolyTime_mapCtx (isPolyTime_const (α := (List Bool × ℕ) × ℕ) spec.stkPairs) hL))
  -- 7a. clCtrlNoRead
  have h7a : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length)).flatMap (fun t =>
        spec.ctrlNoRead.map (fun qq =>
          [(vCtrl spec.Q_num t qq.1, true), (vCtrl spec.Q_num (t + 1) qq.2, false)]))) := by
    let ctxTy := (List Bool × ℕ) × (ℕ × ℕ)
    have hT : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
    have hTp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
    have hL := isPolyTime_litList2
      (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT (compP isPolyTime_snd isPolyTime_fst))
        (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hTp1 (compP isPolyTime_snd isPolyTime_snd))
        (isPolyTime_const false))
    exact isPolyTime_flatMapCtx hRangeTmicro (isPolyTime_mapCtx (isPolyTime_const (α := List Bool × ℕ) spec.ctrlNoRead) hL)
  -- 7b. clCtrlRead
  have h7b : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length)).flatMap (fun t =>
        spec.ctrlRead.map (fun qkaq =>
          [(vCtrl spec.Q_num t qkaq.1, true),
           (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
              (spec.polyS.eval w.length + 1) spec.A_num t qkaq.2.1 0 qkaq.2.2.1, true),
           (vCtrl spec.Q_num (t + 1) qkaq.2.2.2, false)]))) := by
    let ctxTy := (List Bool × ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))
    have hW : IsPolyTime (fun x : ctxTy => x.1.1) := compP isPolyTime_fst isPolyTime_fst
    have hT : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
    have hTp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
    have hQ : IsPolyTime (fun x : ctxTy => x.2.1) := compP isPolyTime_snd isPolyTime_fst
    have hK : IsPolyTime (fun x : ctxTy => x.2.2.1) := compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_fst
    have hA : IsPolyTime (fun x : ctxTy => x.2.2.2.1) := compP (compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
    have hQ' : IsPolyTime (fun x : ctxTy => x.2.2.2.2) := compP (compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_snd) isPolyTime_snd
    have hL := isPolyTime_litList3
      (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP hW hT1) (compP hW hS1) hT hK (isPolyTime_const 0) hA) (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hTp1 hQ') (isPolyTime_const false))
    exact isPolyTime_flatMapCtx hRangeTmicro (isPolyTime_mapCtx (isPolyTime_const (α := List Bool × ℕ) spec.ctrlRead) hL)
  -- 8a. clStay
  have h8a : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length)).flatMap (fun t =>
        (List.range (spec.polyS.eval w.length + 1)).flatMap (fun p =>
          spec.stkStay.flatMap (fun qk =>
            (List.range spec.A_num).map (fun a =>
              [(vCtrl spec.Q_num t qk.1, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num t qk.2 p a, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num (t + 1) qk.2 p a, false)]))))) := by
    let ctxTy := (((List Bool × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ
    have hW : IsPolyTime (fun x : ctxTy => x.1.1.1.1) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
    have hT : IsPolyTime (fun x : ctxTy => x.1.1.1.2) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
    have hTp1 : IsPolyTime (fun x : ctxTy => x.1.1.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
    have hP : IsPolyTime (fun x : ctxTy => x.1.1.2) := compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd
    have hQ : IsPolyTime (fun x : ctxTy => x.1.2.1) := compP (compP isPolyTime_fst isPolyTime_snd) isPolyTime_fst
    have hK : IsPolyTime (fun x : ctxTy => x.1.2.2) := compP (compP isPolyTime_fst isPolyTime_snd) isPolyTime_snd
    have hA : IsPolyTime (fun x : ctxTy => x.2) := isPolyTime_snd
    have hL := isPolyTime_litList3
      (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP hW hT1) (compP hW hS1) hT hK hP hA) (isPolyTime_const true))
      (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
        (compP hW hT1) (compP hW hS1) hTp1 hK hP hA) (isPolyTime_const false))
    exact isPolyTime_flatMapCtx hRangeTmicro
      (isPolyTime_flatMapCtx (compP isPolyTime_fst hRangeS1)
        (isPolyTime_flatMapCtx (isPolyTime_const (α := (List Bool × ℕ) × ℕ) spec.stkStay)
          (isPolyTime_mapCtx (isPolyTime_const (α := ((List Bool × ℕ) × ℕ) × (ℕ × ℕ)) (List.range spec.A_num)) hL)))
  -- 8b. clPop
  have h8b : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length)).flatMap (fun t =>
        spec.stkPop.flatMap (fun qk =>
          [(vCtrl spec.Q_num t qk.1, true),
           (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
              (spec.polyS.eval w.length + 1) spec.A_num (t + 1) qk.2 (spec.polyS.eval w.length) 0, false)] ::
          (List.range (spec.polyS.eval w.length)).flatMap (fun p =>
            (List.range spec.A_num).map (fun a =>
              [(vCtrl spec.Q_num t qk.1, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num t qk.2 (p + 1) a, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num (t + 1) qk.2 p a, false)]))))) := by
    have hHead : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × ℕ) =>
        [[(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
          (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2
            (spec.polyS.eval ctx.1.1.length) 0, false)]]) := by
      let ctxTy := (List Bool × ℕ) × (ℕ × ℕ)
      have hW : IsPolyTime (fun x : ctxTy => x.1.1) := compP isPolyTime_fst isPolyTime_fst
      have hT : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
      have hTp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
      have hQ : IsPolyTime (fun x : ctxTy => x.2.1) := compP isPolyTime_snd isPolyTime_fst
      have hK : IsPolyTime (fun x : ctxTy => x.2.2) := compP isPolyTime_snd isPolyTime_snd
      exact compP (isPolyTime_litList2
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hTp1 hK (compP hW hS) (isPolyTime_const 0))
          (isPolyTime_const false))) isPolyTime_singleton
    have hTail : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × ℕ) =>
        (List.range (spec.polyS.eval ctx.1.1.length)).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num ctx.1.2 ctx.2.2 (p + 1) a, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2 p a, false)]))) := by
      let ctxTy := (((List Bool × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ
      have hW : IsPolyTime (fun x : ctxTy => x.1.1.1.1) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
      have hT : IsPolyTime (fun x : ctxTy => x.1.1.1.2) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
      have hTp1 : IsPolyTime (fun x : ctxTy => x.1.1.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
      have hQ : IsPolyTime (fun x : ctxTy => x.1.1.2.1) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
      have hK : IsPolyTime (fun x : ctxTy => x.1.1.2.2) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd
      have hP : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
      have hPp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hP (isPolyTime_const 1) isPolyTime_addNat
      have hA : IsPolyTime (fun x : ctxTy => x.2) := isPolyTime_snd
      have hL := isPolyTime_litList3
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hT hK hPp1 hA) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hTp1 hK hP hA) (isPolyTime_const false))
      exact isPolyTime_flatMapCtx (compP (compP isPolyTime_fst isPolyTime_fst) hRangeS)
        (isPolyTime_mapCtx (isPolyTime_const (α := ((List Bool × ℕ) × (ℕ × ℕ)) × ℕ) (List.range spec.A_num)) hL)
    have hBody := pairCompP hHead hTail isPolyTime_append
    have hBody' : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × ℕ) =>
        [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
         (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2
            (spec.polyS.eval ctx.1.1.length) 0, false)] ::
        (List.range (spec.polyS.eval ctx.1.1.length)).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num ctx.1.2 ctx.2.2 (p + 1) a, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2 p a, false)]))) := by
      simpa only [List.singleton_append] using hBody
    exact isPolyTime_flatMapCtx hRangeTmicro
      (isPolyTime_flatMapCtx (isPolyTime_const (α := List Bool × ℕ) spec.stkPop) hBody')
  -- 8c. clPush
  have h8c : IsPolyTime (fun w : List Bool =>
      (List.range (spec.polyTmicro.eval w.length)).flatMap (fun t =>
        spec.stkPush.flatMap (fun qka =>
          [(vCtrl spec.Q_num t qka.1, true),
           (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
              (spec.polyS.eval w.length + 1) spec.A_num (t + 1) qka.2.1 0 qka.2.2, false)] ::
          (List.range (spec.polyS.eval w.length)).flatMap (fun p =>
            (List.range spec.A_num).map (fun a =>
              [(vCtrl spec.Q_num t qka.1, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num t qka.2.1 p a, true),
               (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
                  (spec.polyS.eval w.length + 1) spec.A_num (t + 1) qka.2.1 (p + 1) a, false)]))))) := by
    have hHead : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × (ℕ × ℕ)) =>
        [[(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
          (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2.1 0 ctx.2.2.2, false)]]) := by
      let ctxTy := (List Bool × ℕ) × (ℕ × (ℕ × ℕ))
      have hW : IsPolyTime (fun x : ctxTy => x.1.1) := compP isPolyTime_fst isPolyTime_fst
      have hT : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
      have hTp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
      have hQ : IsPolyTime (fun x : ctxTy => x.2.1) := compP isPolyTime_snd isPolyTime_fst
      have hK : IsPolyTime (fun x : ctxTy => x.2.2.1) := compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_fst
      have hAp : IsPolyTime (fun x : ctxTy => x.2.2.2) := compP (compP isPolyTime_snd isPolyTime_snd) isPolyTime_snd
      exact compP (isPolyTime_litList2
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hTp1 hK (isPolyTime_const 0) hAp)
          (isPolyTime_const false))) isPolyTime_singleton
    have hTail : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × (ℕ × ℕ)) =>
        (List.range (spec.polyS.eval ctx.1.1.length)).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num ctx.1.2 ctx.2.2.1 p a, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2.1 (p + 1) a, false)]))) := by
      let ctxTy := (((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) × ℕ
      have hW : IsPolyTime (fun x : ctxTy => x.1.1.1.1) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_fst
      have hT : IsPolyTime (fun x : ctxTy => x.1.1.1.2) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_fst) isPolyTime_snd
      have hTp1 : IsPolyTime (fun x : ctxTy => x.1.1.1.2 + 1) := pairCompP hT (isPolyTime_const 1) isPolyTime_addNat
      have hQ : IsPolyTime (fun x : ctxTy => x.1.1.2.1) := compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_fst
      have hK : IsPolyTime (fun x : ctxTy => x.1.1.2.2.1) := compP (compP (compP (compP isPolyTime_fst isPolyTime_fst) isPolyTime_snd) isPolyTime_snd) isPolyTime_fst
      have hP : IsPolyTime (fun x : ctxTy => x.1.2) := compP isPolyTime_fst isPolyTime_snd
      have hPp1 : IsPolyTime (fun x : ctxTy => x.1.2 + 1) := pairCompP hP (isPolyTime_const 1) isPolyTime_addNat
      have hA : IsPolyTime (fun x : ctxTy => x.2) := isPolyTime_snd
      have hL := isPolyTime_litList3
        (isPolyTime_pair (isPolyTime_vCtrl_of spec.Q_num hT hQ) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hT hK hP hA) (isPolyTime_const true))
        (isPolyTime_pair (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num
          (compP hW hT1) (compP hW hS1) hTp1 hK hPp1 hA) (isPolyTime_const false))
      exact isPolyTime_flatMapCtx (compP (compP isPolyTime_fst isPolyTime_fst) hRangeS)
        (isPolyTime_mapCtx (isPolyTime_const (α := ((List Bool × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) (List.range spec.A_num)) hL)
    have hBody := pairCompP hHead hTail isPolyTime_append
    have hBody' : IsPolyTime (fun ctx : (List Bool × ℕ) × (ℕ × (ℕ × ℕ)) =>
        [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
         (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
            (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2.1 0 ctx.2.2.2, false)] ::
        (List.range (spec.polyS.eval ctx.1.1.length)).flatMap (fun p =>
          (List.range spec.A_num).map (fun a =>
            [(vCtrl spec.Q_num ctx.1.2 ctx.2.1, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num ctx.1.2 ctx.2.2.1 p a, true),
             (vStk (spec.polyTmicro.eval ctx.1.1.length + 1) spec.Q_num spec.K_num
                (spec.polyS.eval ctx.1.1.length + 1) spec.A_num (ctx.1.2 + 1) ctx.2.2.1 (p + 1) a, false)]))) := by
      simpa only [List.singleton_append] using hBody
    exact isPolyTime_flatMapCtx hRangeTmicro
      (isPolyTime_flatMapCtx (isPolyTime_const (α := List Bool × ℕ) spec.stkPush) hBody')
  -- 9. clAcc
  have h9 : IsPolyTime (fun w : List Bool =>
      [[(vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval w.length + 1) spec.A_num (spec.polyTmicro.eval w.length)
          spec.k1 0 spec.a_out_true, false)]]) :=
    compP (compP (isPolyTime_pair
      (isPolyTime_vStk_of spec.Q_num spec.K_num spec.A_num hT1 hS1
        hTmicro (isPolyTime_const spec.k1) (isPolyTime_const 0) (isPolyTime_const spec.a_out_true))
      (isPolyTime_const false)) isPolyTime_singleton) isPolyTime_singleton
  -- Combine all 13 clause lists!
  have hAll :=
    pairCompP
      (pairCompP
        (pairCompP
          (pairCompP
            (pairCompP
              (pairCompP
                (pairCompP
                  (pairCompP
                    (pairCompP
                      (pairCompP
                        (pairCompP
                          (pairCompP h1 h2 isPolyTime_append)
                          h3 isPolyTime_append)
                        h4 isPolyTime_append)
                      h5 isPolyTime_append)
                    h6a isPolyTime_append)
                  h6b isPolyTime_append)
                h7a isPolyTime_append)
              h7b isPolyTime_append)
            h8a isPolyTime_append)
          h8b isPolyTime_append)
        h8c isPolyTime_append)
      h9 isPolyTime_append
  unfold compileSpec
  exact isPolyTime_pair (isPolyTime_unaryPoly (polyNumVars spec)) hAll

/-! ### 4D. Micro-Step `FinTM2` Semantics and Concrete `tmToSpec` Reduction -/

section MicroStep

def subStmts {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → List (TM2.Stmt Γ Λ σ)
  | s@(.push _ _ q) => s :: subStmts q
  | s@(.peek _ _ q) => s :: subStmts q
  | s@(.pop _ _ q) => s :: subStmts q
  | s@(.load _ q) => s :: subStmts q
  | s@(.branch _ q₁ q₂) => s :: (subStmts q₁ ++ subStmts q₂)
  | s@(.goto _) => [s]
  | s@(.halt) => [s]

lemma mem_subStmts_self {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (s : TM2.Stmt Γ Λ σ) : s ∈ subStmts s := by
  cases s <;> simp [subStmts]

lemma subStmts_subset_of_mem {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {s s' : TM2.Stmt Γ Λ σ} (h : s' ∈ subStmts s) :
    ∀ x ∈ subStmts s', x ∈ subStmts s := by
  induction s with
  | push _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h ⊢
    rcases h with rfl | hq
    · intro x hx; simpa [subStmts] using hx
    · intro x hx; exact Or.inr (ih hq x hx)
  | peek _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h ⊢
    rcases h with rfl | hq
    · intro x hx; simpa [subStmts] using hx
    · intro x hx; exact Or.inr (ih hq x hx)
  | pop _ _ q ih =>
    simp only [subStmts, List.mem_cons] at h ⊢
    rcases h with rfl | hq
    · intro x hx; simpa [subStmts] using hx
    · intro x hx; exact Or.inr (ih hq x hx)
  | load _ q ih =>
    simp only [subStmts, List.mem_cons] at h ⊢
    rcases h with rfl | hq
    · intro x hx; simpa [subStmts] using hx
    · intro x hx; exact Or.inr (ih hq x hx)
  | branch _ q₁ q₂ ih₁ ih₂ =>
    simp only [subStmts, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h1 | h2
    · intro x hx; simpa [subStmts] using hx
    · intro x hx; exact Or.inr (Or.inl (ih₁ h1 x hx))
    · intro x hx; exact Or.inr (Or.inr (ih₂ h2 x hx))
  | goto _ =>
    simp only [subStmts, List.mem_singleton] at h
    subst h; intro x hx; exact hx
  | halt =>
    simp only [subStmts, List.mem_singleton] at h
    subst h; intro x hx; exact hx

def stmtDepth {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtDepth q
  | .peek _ _ q => 1 + stmtDepth q
  | .pop _ _ q => 1 + stmtDepth q
  | .load _ q => 1 + stmtDepth q
  | .branch _ q₁ q₂ => 1 + max (stmtDepth q₁) (stmtDepth q₂)
  | .goto _ => 1
  | .halt => 1

def maxDepth (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtDepth (tm.m l))

structure MicroCfg (tm : FinTM2) where
  ctrl : Option (TM2.Stmt tm.Γ tm.Λ tm.σ × tm.σ)
  stk : ∀ k : tm.K, List (tm.Γ k)

lemma MicroCfg.eq_of_ctrl {tm : FinTM2} {c : MicroCfg tm}
    {x : Option (TM2.Stmt tm.Γ tm.Λ tm.σ × tm.σ)} (h : c.ctrl = x) :
    c = ⟨x, c.stk⟩ := by
  cases c; cases h; rfl

def cfgToMicro (tm : FinTM2) (c : tm.Cfg) : MicroCfg tm :=
  ⟨c.l.map (fun l => (tm.m l, c.var)), c.stk⟩

def microStep (tm : FinTM2) (c : MicroCfg tm) : MicroCfg tm :=
  match c.ctrl with
  | none => ⟨none, c.stk⟩
  | some (.push k f q, v) => ⟨some (q, v), Function.update c.stk k (f v :: c.stk k)⟩
  | some (.peek k f q, v) => ⟨some (q, f v (c.stk k).head?), c.stk⟩
  | some (.pop k f q, v) => ⟨some (q, f v (c.stk k).head?), Function.update c.stk k (c.stk k).tail⟩
  | some (.load f q, v) => ⟨some (q, f v), c.stk⟩
  | some (.branch p q₁ q₂, v) => ⟨some (if p v then q₁ else q₂, v), c.stk⟩
  | some (.goto f, v) => ⟨some (tm.m (f v), v), c.stk⟩
  | some (.halt, _) => ⟨none, c.stk⟩

lemma microStep_none_iter (tm : FinTM2) (S : ∀ k : tm.K, List (tm.Γ k)) (d : ℕ) :
    (microStep tm)^[d] ⟨none, S⟩ = ⟨none, S⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih

lemma microStep_stk_length_le (tm : FinTM2) (c : MicroCfg tm) (k : tm.K) :
    ((microStep tm c).stk k).length ≤ (c.stk k).length + 1 := by
  rcases c with ⟨ctrl, S⟩
  rcases ctrl with _ | ⟨s, v⟩
  · simp [microStep]
  · cases s with
    | push k' f q =>
      simp only [microStep]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    | peek k' f q => simp [microStep]
    | pop k' f q =>
      simp only [microStep]
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self]
        cases S k with
        | nil => simp
        | cons _ _ => simp; omega
      · simp [Function.update_of_ne hk]
    | load f q => simp [microStep]
    | branch p q₁ q₂ => simp [microStep]
    | goto f => simp [microStep]
    | halt => simp [microStep]

lemma microRun_stk_length_le (tm : FinTM2) (c : MicroCfg tm) (t : ℕ) (k : tm.K) :
    (((microStep tm)^[t] c).stk k).length ≤ (c.stk k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := microStep_stk_length_le tm ((microStep tm)^[t] c) k
    omega

lemma stepAux_micro (tm : FinTM2) (s : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ)
    (S : ∀ k : tm.K, List (tm.Γ k)) :
    ∃ d : ℕ, d ≤ stmtDepth s ∧
      (microStep tm)^[d] ⟨some (s, v), S⟩ = cfgToMicro tm (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    obtain ⟨d, hd, heq⟩ := ih v (Function.update S k (f v :: S k))
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact heq
  | peek k f q ih =>
    obtain ⟨d, hd, heq⟩ := ih (f v (S k).head?) S
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact heq
  | pop k f q ih =>
    obtain ⟨d, hd, heq⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail)
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact heq
  | load f q ih =>
    obtain ⟨d, hd, heq⟩ := ih (f v) S
    refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    exact heq
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases hp : p v
    · obtain ⟨d, hd, heq⟩ := ih₂ v S
      refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [microStep, TM2.stepAux, hp] using heq
    · obtain ⟨d, hd, heq⟩ := ih₁ v S
      refine ⟨d + 1, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      simpa [microStep, TM2.stepAux, hp] using heq
  | goto f =>
    exact ⟨1, by simp [stmtDepth], by simp [microStep, cfgToMicro, TM2.stepAux]⟩
  | halt =>
    exact ⟨1, by simp [stmtDepth], by simp [microStep, cfgToMicro, TM2.stepAux]⟩

lemma evalsTo_micro (tm : FinTM2) (n : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[n] (some c) = some c') :
    ∃ d : ℕ, d ≤ n * maxDepth tm ∧
      (microStep tm)^[d] (cfgToMicro tm c) = cfgToMicro tm c' := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval
    subst heval
    exact ⟨0, by simp, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[n] none = some c' at heval
      have hnone : ∀ m : ℕ, (flip bind tm.step)^[m] none = none := by
        intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at heval
      cases heval
    · change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      obtain ⟨d1, hd1, h1⟩ := stepAux_micro tm (tm.m l) v S
      obtain ⟨d2, hd2, h2⟩ := ih (TM2.stepAux (tm.m l) v S) heval
      let : Fintype tm.Λ := tm.ΛFin
      have hle : stmtDepth (tm.m l) ≤ maxDepth tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtDepth (tm.m l)) (Finset.mem_univ l)
      refine ⟨d2 + d1, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [Function.iterate_add_apply, cfgToMicro]
        change (microStep tm)^[d2] ((microStep tm)^[d1] ⟨some (tm.m l, v), S⟩) = cfgToMicro tm c'
        rw [h1, h2]

lemma evalsTo_micro_halt (tm : FinTM2) (n T_micro : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[n] (some c) = some c') (hhalt : c'.l = none)
    (hT : n * maxDepth tm ≤ T_micro) :
    (microStep tm)^[T_micro] (cfgToMicro tm c) = ⟨none, c'.stk⟩ := by
  obtain ⟨d, hd, hrun⟩ := evalsTo_micro tm n c c' heval
  have hcfg' : cfgToMicro tm c' = ⟨none, c'.stk⟩ := by
    simp [cfgToMicro, hhalt]
  rw [hcfg'] at hrun
  have hsplit : T_micro = (T_micro - d) + d := by omega
  rw [hsplit, Function.iterate_add_apply, hrun, microStep_none_iter]

end MicroStep

/-! ### 4E. Helpers for `pairEnc` and Certificate Prefix Extraction -/

lemma pairEnc_length (w cert : List Bool) :
    (pairEnc w cert).length = 2 * w.length + 1 + cert.length := by
  induction w with
  | nil => simp [pairEnc]; omega
  | cons b w ih =>
    simp only [pairEnc, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

lemma pairEnc_getElem?_two_mul (w cert : List Bool) {i : ℕ} (hi : i < w.length) :
    (pairEnc w cert)[2 * i]? = some true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => simp [pairEnc]
    | succ i =>
      simp only [pairEnc, List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
      rw [hidx]
      exact ih (by simpa using hi)

lemma pairEnc_getElem?_two_mul_succ (w cert : List Bool) {i : ℕ} (hi : i < w.length) :
    (pairEnc w cert)[2 * i + 1]? = some (w[i]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => simp [pairEnc]
    | succ i =>
      simp only [pairEnc, List.flatMap_cons, List.cons_append, List.nil_append]
      have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
      rw [hidx]
      exact ih (by simpa using hi)

lemma pairEnc_getElem?_delim (w cert : List Bool) :
    (pairEnc w cert)[2 * w.length]? = some false := by
  induction w with
  | nil => simp [pairEnc]
  | cons b w ih =>
    simp only [pairEnc, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    have hidx : 2 * (w.length + 1) = (2 * w.length) + 2 := by omega
    rw [hidx]
    exact ih

lemma pairEnc_getElem?_cert (w cert : List Bool) (j : ℕ) :
    (pairEnc w cert)[2 * w.length + 1 + j]? = cert[j]? := by
  induction w with
  | nil => simp [pairEnc, Nat.add_comm]
  | cons b w ih =>
    simp only [pairEnc, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
    have hidx : 2 * (w.length + 1) + 1 + j = (2 * w.length + 1 + j) + 2 := by omega
    rw [hidx]
    exact ih

lemma extract_cert_prefix (L : ℕ) (P0 P1 P2 : ℕ → Prop)
    (hchoice : ∀ j < L, P0 j ∨ P1 j ∨ P2 j)
    (hmono : ∀ j, j + 1 < L → P0 j → P0 (j + 1)) :
    ∃ len ≤ L, (∀ j < len, ¬ P0 j ∧ (P1 j ∨ P2 j)) ∧ (∀ j, len ≤ j → j < L → P0 j) := by
  classical
  induction L with
  | zero => exact ⟨0, le_rfl, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ L ih =>
    by_cases hL : P0 L
    · obtain ⟨len, hlen, hlt, hge⟩ := ih
        (fun j hj => hchoice j (by omega))
        (fun j hj => hmono j (by omega))
      refine ⟨len, by omega, hlt, fun j hjl hjL => ?_⟩
      by_cases hjeq : j = L
      · subst hjeq; exact hL
      · exact hge j hjl (by omega)
    · have hnot0 : ∀ j ≤ L, ¬ P0 j := by
        intro j hj
        have hstep : ∀ d : ℕ, j + d ≤ L → P0 j → P0 (j + d) := by
          intro d
          induction d with
          | zero => intro _ hp; simpa using hp
          | succ d ihd =>
            intro hd hp
            have h1 := ihd (by omega) hp
            have h2 := hmono (j + d) (by omega) h1
            simpa [Nat.add_assoc] using h2
        intro hp
        exact hL (by simpa [Nat.add_sub_cancel' hj] using hstep (L - j) (by omega) hp)
      refine ⟨L + 1, le_rfl, fun j hj => ?_, fun j hjl hjL => by omega⟩
      have h0 : ¬ P0 j := hnot0 j (by omega)
      rcases hchoice j hj with hp0 | hp12
      · exact absurd hp0 h0
      · exact ⟨h0, hp12⟩

lemma polynomial_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i))

/-! ### 4F. Concrete `tmToSpec` and Correctness (`CNFSat ↔ ∃ c, ...`) -/

section ConcreteSpec

open scoped Classical

variable {V : List Bool → Bool}
  (M : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode V)

noncomputable def kList : List M.tm.K :=
  letI : Fintype M.tm.K := M.tm.kFin
  (Finset.univ : Finset M.tm.K).toList

noncomputable def stmtList : List (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) :=
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  ((Finset.univ : Finset M.tm.Λ).toList.flatMap (fun l => subStmts (M.tm.m l))).dedup

noncomputable def σList : List M.tm.σ :=
  letI : Fintype M.tm.σ := M.tm.σFin
  (Finset.univ : Finset M.tm.σ).toList

noncomputable def ctrlList : List (Option (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ × M.tm.σ)) :=
  none :: ((stmtList M).flatMap (fun s => (σList M).map (fun v => some (s, v)))).dedup

noncomputable def symList (k : M.tm.K) : List (M.tm.Γ k) :=
  letI : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  let initSyms : List (M.tm.Γ k) :=
    if h : k = M.tm.k₀ then (Finset.univ : Finset (M.tm.Γ M.tm.k₀)).toList.map (fun x => h ▸ x) else []
  let outSyms : List (M.tm.Γ k) :=
    if h : k = M.tm.k₁ then [h ▸ M.outputAlphabet.invFun false, h ▸ M.outputAlphabet.invFun true] else []
  let pushSyms : List (M.tm.Γ k) :=
    (stmtList M).flatMap (fun s =>
      match s with
      | .push k' f _ => if h : k' = k then (σList M).map (fun v => h ▸ f v) else []
      | _ => [])
  (initSyms ++ outSyms ++ pushSyms).dedup

noncomputable def optSymList (k : M.tm.K) : List (Option (M.tm.Γ k)) :=
  none :: (symList M k).map some

noncomputable def Q_num : ℕ := (ctrlList M).length
noncomputable def K_num : ℕ := (kList M).length
noncomputable def A_num : ℕ :=
  letI : Fintype M.tm.K := M.tm.kFin
  Finset.univ.sup (fun k : M.tm.K => (optSymList M k).length)

noncomputable def kIdx (k : M.tm.K) : ℕ := (kList M).idxOf k
noncomputable def ctrlIdx (c : Option (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ × M.tm.σ)) : ℕ :=
  (ctrlList M).idxOf c
noncomputable def optSymIdx (k : M.tm.K) (o : Option (M.tm.Γ k)) : ℕ :=
  (optSymList M k).idxOf o

lemma mem_kList (k : M.tm.K) : k ∈ kList M := by
  let : Fintype M.tm.K := M.tm.kFin
  simp [kList]

lemma kIdx_lt (k : M.tm.K) : kIdx M k < K_num M :=
  List.idxOf_lt_length_of_mem (mem_kList M k)

lemma kIdx_inj {k₁ k₂ : M.tm.K} (h : kIdx M k₁ = kIdx M k₂) : k₁ = k₂ := by
  have h1 := List.getElem_idxOf (kIdx_lt M k₁)
  have h2 := List.getElem_idxOf (kIdx_lt M k₂)
  rw [← h1, ← h2]
  congr 1

lemma mem_stmtList_main (l : M.tm.Λ) : M.tm.m l ∈ stmtList M := by
  let : Fintype M.tm.Λ := M.tm.ΛFin
  rw [stmtList, List.mem_dedup, List.mem_flatMap]
  exact ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), mem_subStmts_self _⟩

lemma stmtList_closed {s s' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hs : s ∈ stmtList M) (hsub : s' ∈ subStmts s) : s' ∈ stmtList M := by
  let : Fintype M.tm.Λ := M.tm.ΛFin
  rw [stmtList, List.mem_dedup, List.mem_flatMap] at hs ⊢
  obtain ⟨l, hl, hsl⟩ := hs
  exact ⟨l, hl, subStmts_subset_of_mem hsl s' hsub⟩

lemma mem_σList (v : M.tm.σ) : v ∈ σList M := by
  let : Fintype M.tm.σ := M.tm.σFin
  simp [σList]

lemma mem_ctrlList_none : none ∈ ctrlList M := by simp [ctrlList]

lemma mem_ctrlList_some {s : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ} {v : M.tm.σ}
    (hs : s ∈ stmtList M) : some (s, v) ∈ ctrlList M := by
  rw [ctrlList, List.mem_cons]
  right
  rw [List.mem_dedup, List.mem_flatMap]
  exact ⟨s, hs, List.mem_map.mpr ⟨v, mem_σList M v, rfl⟩⟩

lemma ctrlIdx_lt {c : Option (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ × M.tm.σ)}
    (hc : c ∈ ctrlList M) : ctrlIdx M c < Q_num M :=
  List.idxOf_lt_length_of_mem hc

lemma ctrlIdx_inj {c₁ c₂ : Option (TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ × M.tm.σ)}
    (h1 : c₁ ∈ ctrlList M) (h2 : c₂ ∈ ctrlList M) (heq : ctrlIdx M c₁ = ctrlIdx M c₂) :
    c₁ = c₂ := by
  have g1 := List.getElem_idxOf (ctrlIdx_lt M h1)
  have g2 := List.getElem_idxOf (ctrlIdx_lt M h2)
  rw [← g1, ← g2]
  congr 1

lemma mem_symList_k0 (x : M.tm.Γ M.tm.k₀) : x ∈ symList M M.tm.k₀ := by
  let : Fintype (M.tm.Γ M.tm.k₀) := M.tm.Γk₀Fin
  rw [symList, List.mem_dedup]
  apply List.mem_append_left
  apply List.mem_append_left
  simp

lemma mem_symList_k1 (b : Bool) : M.outputAlphabet.invFun b ∈ symList M M.tm.k₁ := by
  rw [symList, List.mem_dedup]
  apply List.mem_append_left
  apply List.mem_append_right
  cases b <;> simp

lemma mem_symList_push {k : M.tm.K} {f : M.tm.σ → M.tm.Γ k} {q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ}
    (hs : TM2.Stmt.push k f q ∈ stmtList M) (v : M.tm.σ) :
    f v ∈ symList M k := by
  rw [symList, List.mem_dedup]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  exact ⟨.push k f q, hs, by simp [mem_σList]⟩

lemma mem_optSymList_none (k : M.tm.K) : none ∈ optSymList M k := by simp [optSymList]

lemma mem_optSymList_some {k : M.tm.K} {x : M.tm.Γ k} (hx : x ∈ symList M k) :
    some x ∈ optSymList M k := by
  rw [optSymList, List.mem_cons]
  exact Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩)

lemma optSymIdx_none (k : M.tm.K) : optSymIdx M k none = 0 := by
  simp [optSymIdx, optSymList]

lemma optSymIdx_lt_list {k : M.tm.K} {o : Option (M.tm.Γ k)} (ho : o ∈ optSymList M k) :
    optSymIdx M k o < (optSymList M k).length :=
  List.idxOf_lt_length_of_mem ho

lemma optSymIdx_lt {k : M.tm.K} {o : Option (M.tm.Γ k)} (ho : o ∈ optSymList M k) :
    optSymIdx M k o < A_num M := by
  let : Fintype M.tm.K := M.tm.kFin
  exact lt_of_lt_of_le (optSymIdx_lt_list M ho)
    (Finset.le_sup (f := fun k : M.tm.K => (optSymList M k).length) (Finset.mem_univ k))

lemma optSymIdx_inj {k : M.tm.K} {o₁ o₂ : Option (M.tm.Γ k)}
    (h1 : o₁ ∈ optSymList M k) (h2 : o₂ ∈ optSymList M k)
    (heq : optSymIdx M k o₁ = optSymIdx M k o₂) : o₁ = o₂ := by
  have g1 := List.getElem_idxOf (optSymIdx_lt_list M h1)
  have g2 := List.getElem_idxOf (optSymIdx_lt_list M h2)
  rw [← g1, ← g2]
  congr 1

lemma microRun_closed (inp : List (M.tm.Γ M.tm.k₀)) (t : ℕ) :
    let cfg := (microStep M.tm)^[t] (cfgToMicro M.tm (initList M.tm inp))
    cfg.ctrl ∈ ctrlList M ∧ ∀ k : M.tm.K, ∀ x ∈ cfg.stk k, x ∈ symList M k := by
  induction t with
  | zero =>
    constructor
    · simp only [Function.iterate_zero_apply, cfgToMicro, initList, Option.map_some]
      exact mem_ctrlList_some M (mem_stmtList_main M M.tm.main)
    · intro k x hx
      simp only [Function.iterate_zero_apply, cfgToMicro, initList] at hx
      split_ifs at hx with hk
      · subst hk; exact mem_symList_k0 M x
      · simp at hx
  | succ t ih =>
    obtain ⟨hctrl, hstk⟩ := ih
    rw [Function.iterate_succ_apply']
    set c := (microStep M.tm)^[t] (cfgToMicro M.tm (initList M.tm inp))
    rcases hc : c.ctrl with _ | ⟨s, v⟩
    · refine ⟨by simp [microStep, hc, mem_ctrlList_none], fun k x hx => ?_⟩
      simp only [microStep, hc] at hx; exact hstk k x hx
    · have hs : s ∈ stmtList M := by
        rw [hc, ctrlList, List.mem_cons] at hctrl
        rcases hctrl with h0 | h1
        · cases h0
        · rw [List.mem_dedup, List.mem_flatMap] at h1
          obtain ⟨s', hs', hv'⟩ := h1
          rcases List.mem_map.mp hv' with ⟨v', _, heq⟩
          have hss' : s' = s := (Prod.mk.inj (Option.some.inj heq)).1
          exact hss' ▸ hs'
      cases s with
      | push k' f q =>
        have hq : q ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_some M hq, fun k x hx => ?_⟩
        simp only [microStep, hc] at hx
        by_cases hk : k = k'
        · subst hk
          simp only [Function.update_self, List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact mem_symList_push M hs v
          · exact hstk k x hmem
        · rw [Function.update_of_ne hk] at hx
          exact hstk k x hx
      | peek k' f q =>
        have hq : q ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_some M hq, fun k x hx => ?_⟩
        simp only [microStep, hc] at hx; exact hstk k x hx
      | pop k' f q =>
        have hq : q ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_some M hq, fun k x hx => ?_⟩
        simp only [microStep, hc] at hx
        by_cases hk : k = k'
        · subst hk
          simp only [Function.update_self] at hx
          exact hstk k x (List.mem_of_mem_tail hx)
        · rw [Function.update_of_ne hk] at hx
          exact hstk k x hx
      | load f q =>
        have hq : q ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_some M hq, fun k x hx => ?_⟩
        simp only [microStep, hc] at hx; exact hstk k x hx
      | branch p q₁ q₂ =>
        have hq1 : q₁ ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        have hq2 : q₂ ∈ stmtList M := stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        refine ⟨?_, fun k x hx => by simp only [microStep, hc] at hx; exact hstk k x hx⟩
        simp only [microStep, hc]
        split_ifs
        · exact mem_ctrlList_some M hq1
        · exact mem_ctrlList_some M hq2
      | goto f =>
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_some M (mem_stmtList_main M (f v)),
          fun k x hx => ?_⟩
        simp only [microStep, hc] at hx; exact hstk k x hx
      | halt =>
        refine ⟨by simpa [microStep, hc] using mem_ctrlList_none M, fun k x hx => ?_⟩
        simp only [microStep, hc] at hx; exact hstk k x hx

lemma mem_optSymList_getElem? {k : M.tm.K} {xs : List (M.tm.Γ k)}
    (hxs : ∀ x ∈ xs, x ∈ symList M k) (p : ℕ) :
    xs[p]? ∈ optSymList M k := by
  cases h : xs[p]? with
  | none => exact mem_optSymList_none M k
  | some x => exact mem_optSymList_some M (hxs x (List.mem_of_getElem? h))

noncomputable def tmToSpec (p_cert : Polynomial ℕ) : MachineSpec :=
  let polyNin : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + p_cert
  let polyTm : Polynomial ℕ := (M.time.comp polyNin) * Polynomial.C (maxDepth M.tm) + Polynomial.C 1
  let polyS : Polynomial ℕ := polyNin + polyTm + Polynomial.C 1
  { Q_num := Q_num M
    K_num := K_num M
    A_num := A_num M
    q_init := ctrlIdx M (some (M.tm.m M.tm.main, M.tm.initialState))
    k0 := kIdx M M.tm.k₀
    k1 := kIdx M M.tm.k₁
    a_in_false := optSymIdx M M.tm.k₀ (some (M.inputAlphabet.invFun false))
    a_in_true := optSymIdx M M.tm.k₀ (some (M.inputAlphabet.invFun true))
    a_out_true := optSymIdx M M.tm.k₁ (some (M.outputAlphabet.invFun true))
    polyLc := p_cert
    polyTmicro := polyTm
    polyS := polyS
    ctrlPairs :=
      (List.range (Q_num M)).flatMap (fun q₁ =>
        (List.range (Q_num M)).filterMap (fun q₂ => if q₁ < q₂ then some (q₁, q₂) else none))
    stkPairs :=
      (List.range (K_num M)).flatMap (fun k =>
        (List.range (A_num M)).flatMap (fun a₁ =>
          (List.range (A_num M)).filterMap (fun a₂ => if a₁ < a₂ then some (k, (a₁, a₂)) else none)))
    nonK0Stacks :=
      (List.range (K_num M)).filter (fun k => decide (k ≠ kIdx M M.tm.k₀))
    ctrlNoRead :=
      (ctrlList M).flatMap (fun c =>
        match c with
        | none => [(ctrlIdx M none, ctrlIdx M none)]
        | some (.push _ _ q', v) => [(ctrlIdx M c, ctrlIdx M (some (q', v)))]
        | some (.load f q', v) => [(ctrlIdx M c, ctrlIdx M (some (q', f v)))]
        | some (.branch p q₁ q₂, v) => [(ctrlIdx M c, ctrlIdx M (some (if p v then q₁ else q₂, v)))]
        | some (.goto f, v) => [(ctrlIdx M c, ctrlIdx M (some (M.tm.m (f v), v)))]
        | some (.halt, _) => [(ctrlIdx M c, ctrlIdx M none)]
        | some (.peek _ _ _, _) => []
        | some (.pop _ _ _, _) => [])
    ctrlRead :=
      (ctrlList M).flatMap (fun c =>
        match c with
        | some (.peek k' f q', v) =>
          (optSymList M k').map (fun o => (ctrlIdx M c, (kIdx M k', (optSymIdx M k' o, ctrlIdx M (some (q', f v o))))))
        | some (.pop k' f q', v) =>
          (optSymList M k').map (fun o => (ctrlIdx M c, (kIdx M k', (optSymIdx M k' o, ctrlIdx M (some (q', f v o))))))
        | _ => [])
    stkStay :=
      (ctrlList M).flatMap (fun c =>
        (kList M).flatMap (fun k =>
          match c with
          | some (.push k' _ _, _) => if k = k' then [] else [(ctrlIdx M c, kIdx M k)]
          | some (.pop k' _ _, _) => if k = k' then [] else [(ctrlIdx M c, kIdx M k)]
          | _ => [(ctrlIdx M c, kIdx M k)]))
    stkPop :=
      (ctrlList M).flatMap (fun c =>
        match c with
        | some (.pop k' _ _, _) => [(ctrlIdx M c, kIdx M k')]
        | _ => [])
    stkPush :=
      (ctrlList M).flatMap (fun c =>
        match c with
        | some (.push k' f _, v) => [(ctrlIdx M c, (kIdx M k', optSymIdx M k' (some (f v))))]
        | _ => []) }

lemma tmToSpec_wellFormed (p_cert : Polynomial ℕ) (w : List Bool) :
    WellFormedCNF (compileSpec (tmToSpec M p_cert) w) := by
  set spec := tmToSpec M p_cert
  set T_micro := spec.polyTmicro.eval w.length
  set T1 := T_micro + 1
  set S := spec.polyS.eval w.length
  set S1 := S + 1
  set L_c := spec.polyLc.eval w.length
  set N_in := 2 * w.length + 1 + L_c
  have hS_eq : S = N_in + T_micro + 1 := by
    simp only [S, spec, tmToSpec, N_in, T_micro, L_c, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hlen : (compileSpec spec w).1.length = T1 * spec.Q_num + T1 * spec.K_num * S1 * spec.A_num := by
    simp only [compileSpec, unaryPoly_length, polyNumVars_eval, T1, S1, T_micro, S]
  have hvc_lt : ∀ t q, t < T1 → q < spec.Q_num → vCtrl spec.Q_num t q < (compileSpec spec w).1.length := by
    intro t q ht hq
    rw [hlen]
    exact lt_of_lt_of_le (vCtrl_lt ht hq) (Nat.le_add_right _ _)
  have hvs_lt : ∀ t k p a, t < T1 → k < spec.K_num → p < S1 → a < spec.A_num →
      vStk T1 spec.Q_num spec.K_num S1 spec.A_num t k p a < (compileSpec spec w).1.length := by
    intro t k p a ht hk hp ha
    rw [hlen]
    exact vStk_lt ht hk hp ha
  have hA0 : 0 < spec.A_num := by
    change 0 < A_num M
    rw [← optSymIdx_none M M.tm.k₀]
    exact optSymIdx_lt M (mem_optSymList_none M M.tm.k₀)
  have hq_init : spec.q_init < spec.Q_num :=
    ctrlIdx_lt M (mem_ctrlList_some M (mem_stmtList_main M M.tm.main))
  have hk0 : spec.k0 < spec.K_num := kIdx_lt M M.tm.k₀
  have hk1 : spec.k1 < spec.K_num := kIdx_lt M M.tm.k₁
  have ha_f : spec.a_in_false < spec.A_num :=
    optSymIdx_lt M (mem_optSymList_some M (mem_symList_k0 M _))
  have ha_t : spec.a_in_true < spec.A_num :=
    optSymIdx_lt M (mem_optSymList_some M (mem_symList_k0 M _))
  have ha_out : spec.a_out_true < spec.A_num :=
    optSymIdx_lt M (mem_optSymList_some M (mem_symList_k1 M true))
  have hstmt_of_ctrl : ∀ s v, some (s, v) ∈ ctrlList M → s ∈ stmtList M := by
    intro s v hc
    rw [ctrlList, List.mem_cons] at hc
    rcases hc with h0 | h1
    · cases h0
    · rw [List.mem_dedup, List.mem_flatMap] at h1
      obtain ⟨s', hs', hv'⟩ := h1
      rcases List.mem_map.mp hv' with ⟨_, _, heq⟩
      exact (Prod.mk.inj (Option.some.inj heq)).1 ▸ hs'
  intro cl hcl
  simp only [compileSpec, List.mem_append] at hcl
  rcases hcl with (((((((((((h1 | h2) | h3) | h4) | h5) | h6a) | h6b) | h7a) | h7b) | h8a) | h8b) | h8c) | h9
  · -- 1. clInitCtrl
    simp only [List.mem_singleton] at h1; subst h1
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl
    exact hvc_lt 0 spec.q_init (by omega) hq_init
  · -- 2. clInitNonK0
    rcases List.mem_flatMap.mp h2 with ⟨k, hk, h2⟩
    rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
    have hklt : k < spec.K_num := List.mem_range.mp (List.mem_filter.mp hk).1
    have hplt : p < S1 := List.mem_range.mp hp
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl
    exact hvs_lt 0 k p 0 (by omega) hklt hplt hA0
  · -- 3. clInitW
    rcases List.mem_cons.mp h3 with rfl | h3a
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_singleton] at hl; subst hl
      exact hvs_lt 0 spec.k0 (2 * w.length) spec.a_in_false (by omega) hk0 (by omega) ha_f
    · rcases List.mem_flatMap.mp h3a with ⟨i, hi, h3a⟩
      have hilt : i < w.length := List.mem_range.mp hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3a
      rcases h3a with rfl | rfl
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_singleton] at hl; subst hl
        exact hvs_lt 0 spec.k0 (2 * i) spec.a_in_true (by omega) hk0 (by omega) ha_t
      · refine ⟨by simp, fun l hl => ?_⟩
        simp only [List.mem_singleton] at hl; subst hl
        have ha : (if w[i]?.getD false then spec.a_in_true else spec.a_in_false) < spec.A_num := by
          split_ifs <;> assumption
        exact hvs_lt 0 spec.k0 (2 * i + 1) _ (by omega) hk0 (by omega) ha
  · -- 4. clInitCert
    rcases List.mem_flatMap.mp h4 with ⟨j, hj, h4⟩
    have hjlt : j < L_c := List.mem_range.mp hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with rfl | rfl
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hvs_lt 0 spec.k0 _ 0 (by omega) hk0 (by omega) hA0
      · exact hvs_lt 0 spec.k0 _ spec.a_in_false (by omega) hk0 (by omega) ha_f
      · exact hvs_lt 0 spec.k0 _ spec.a_in_true (by omega) hk0 (by omega) ha_t
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hvs_lt 0 spec.k0 _ 0 (by omega) hk0 (by omega) hA0
      · exact hvs_lt 0 spec.k0 _ 0 (by omega) hk0 (by omega) hA0
  · -- 5. clInitTail
    rcases List.mem_map.mp h5 with ⟨j, hj, rfl⟩
    have hjlt : j < T_micro + 2 := List.mem_range.mp hj
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl
    exact hvs_lt 0 spec.k0 (N_in + j) 0 (by omega) hk0 (by omega) hA0
  · -- 6a. clAmoCtrl
    rcases List.mem_flatMap.mp h6a with ⟨t, ht, h6a⟩
    rcases List.mem_map.mp h6a with ⟨⟨q₁, q₂⟩, hqq, rfl⟩
    have htlt : t < T1 := List.mem_range.mp ht
    rcases List.mem_flatMap.mp hqq with ⟨q₁', hq1, hqq⟩
    rcases List.mem_filterMap.mp hqq with ⟨q₂', hq2, hsome⟩
    split_ifs at hsome with hlt
    rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, rfl⟩
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hvc_lt t q₁' htlt (List.mem_range.mp hq1)
    · exact hvc_lt t q₂' htlt (List.mem_range.mp hq2)
  · -- 6b. clAmoStk
    rcases List.mem_flatMap.mp h6b with ⟨t, ht, h6b⟩
    rcases List.mem_flatMap.mp h6b with ⟨p, hp, h6b⟩
    rcases List.mem_map.mp h6b with ⟨⟨k, a₁, a₂⟩, hkaa, rfl⟩
    have htlt : t < T1 := List.mem_range.mp ht
    have hplt : p < S1 := List.mem_range.mp hp
    rcases List.mem_flatMap.mp hkaa with ⟨k', hk', hkaa⟩
    rcases List.mem_flatMap.mp hkaa with ⟨a₁', ha1, hkaa⟩
    rcases List.mem_filterMap.mp hkaa with ⟨a₂', ha2, hsome⟩
    split_ifs at hsome with hlt
    rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hvs_lt t k' p a₁' htlt (List.mem_range.mp hk') hplt (List.mem_range.mp ha1)
    · exact hvs_lt t k' p a₂' htlt (List.mem_range.mp hk') hplt (List.mem_range.mp ha2)
  · -- 7a. clCtrlNoRead
    rcases List.mem_flatMap.mp h7a with ⟨t, ht, h7a⟩
    rcases List.mem_map.mp h7a with ⟨⟨q₁, q₂⟩, hqq, rfl⟩
    have htlt : t < T_micro := List.mem_range.mp ht
    rcases List.mem_flatMap.mp hqq with ⟨c, hc, hqq⟩
    have hq12 : q₁ < spec.Q_num ∧ q₂ < spec.Q_num := by
      rcases c with _ | ⟨s, v⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hqq
        rcases hqq with ⟨rfl, rfl⟩
        exact ⟨ctrlIdx_lt M (mem_ctrlList_none M), ctrlIdx_lt M (mem_ctrlList_none M)⟩
      · have hs := hstmt_of_ctrl s v hc
        cases s with
        | push k' f q' =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rcases hqq with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, ctrlIdx_lt M (mem_ctrlList_some M (stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])))⟩
        | load f q' =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rcases hqq with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, ctrlIdx_lt M (mem_ctrlList_some M (stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])))⟩
        | branch p q₁' q₂' =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rcases hqq with ⟨rfl, rfl⟩
          refine ⟨ctrlIdx_lt M hc, ctrlIdx_lt M (mem_ctrlList_some M ?_)⟩
          split_ifs
          · exact stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
          · exact stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])
        | goto f =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rcases hqq with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, ctrlIdx_lt M (mem_ctrlList_some M (mem_stmtList_main M _))⟩
        | halt =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rcases hqq with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, ctrlIdx_lt M (mem_ctrlList_none M)⟩
        | peek _ _ _ => simp at hqq
        | pop _ _ _ => simp at hqq
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hvc_lt t q₁ (by omega) hq12.1
    · exact hvc_lt (t + 1) q₂ (by omega) hq12.2
  · -- 7b. clCtrlRead
    rcases List.mem_flatMap.mp h7b with ⟨t, ht, h7b⟩
    rcases List.mem_map.mp h7b with ⟨⟨q₁, k, a, q₂⟩, hqkaq, rfl⟩
    have htlt : t < T_micro := List.mem_range.mp ht
    rcases List.mem_flatMap.mp hqkaq with ⟨c, hc, hqkaq⟩
    have hbd : q₁ < spec.Q_num ∧ k < spec.K_num ∧ a < spec.A_num ∧ q₂ < spec.Q_num := by
      rcases c with _ | ⟨s, v⟩
      · simp at hqkaq
      · have hs := hstmt_of_ctrl s v hc
        cases s with
        | peek k' f q' =>
          rcases List.mem_map.mp hqkaq with ⟨o, ho, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, kIdx_lt M k', optSymIdx_lt M ho,
            ctrlIdx_lt M (mem_ctrlList_some M (stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])))⟩
        | pop k' f q' =>
          rcases List.mem_map.mp hqkaq with ⟨o, ho, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, kIdx_lt M k', optSymIdx_lt M ho,
            ctrlIdx_lt M (mem_ctrlList_some M (stmtList_closed M hs (by simp [subStmts, mem_subStmts_self])))⟩
        | _ => simp at hqkaq
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hvc_lt t q₁ (by omega) hbd.1
    · exact hvs_lt t k 0 a (by omega) hbd.2.1 (by omega) hbd.2.2.1
    · exact hvc_lt (t + 1) q₂ (by omega) hbd.2.2.2
  · -- 8a. clStay
    rcases List.mem_flatMap.mp h8a with ⟨t, ht, h8a⟩
    rcases List.mem_flatMap.mp h8a with ⟨p, hp, h8a⟩
    rcases List.mem_flatMap.mp h8a with ⟨⟨q, k⟩, hqk, h8a⟩
    rcases List.mem_map.mp h8a with ⟨a, ha, rfl⟩
    have htlt : t < T_micro := List.mem_range.mp ht
    have hplt : p < S1 := List.mem_range.mp hp
    have halt : a < spec.A_num := List.mem_range.mp ha
    rcases List.mem_flatMap.mp hqk with ⟨c, hc, hqk⟩
    rcases List.mem_flatMap.mp hqk with ⟨k', _, hqk⟩
    have hbd : q < spec.Q_num ∧ k < spec.K_num := by
      rcases c with _ | ⟨s, v⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hqk; rcases hqk with ⟨rfl, rfl⟩
        exact ⟨ctrlIdx_lt M hc, kIdx_lt M k'⟩
      · cases s with
        | push k'' _ _ =>
          dsimp only at hqk
          split_ifs at hqk
          · simp at hqk
          · simp only [List.mem_singleton, Prod.mk.injEq] at hqk; rcases hqk with ⟨rfl, rfl⟩
            exact ⟨ctrlIdx_lt M hc, kIdx_lt M k'⟩
        | pop k'' _ _ =>
          dsimp only at hqk
          split_ifs at hqk
          · simp at hqk
          · simp only [List.mem_singleton, Prod.mk.injEq] at hqk; rcases hqk with ⟨rfl, rfl⟩
            exact ⟨ctrlIdx_lt M hc, kIdx_lt M k'⟩
        | _ =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqk; rcases hqk with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, kIdx_lt M k'⟩
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hvc_lt t q (by omega) hbd.1
    · exact hvs_lt t k p a (by omega) hbd.2 hplt halt
    · exact hvs_lt (t + 1) k p a (by omega) hbd.2 hplt halt
  · -- 8b. clPop
    rcases List.mem_flatMap.mp h8b with ⟨t, ht, h8b⟩
    rcases List.mem_flatMap.mp h8b with ⟨⟨q, k⟩, hqk, h8b⟩
    have htlt : t < T_micro := List.mem_range.mp ht
    rcases List.mem_flatMap.mp hqk with ⟨c, hc, hqk⟩
    have hbd : q < spec.Q_num ∧ k < spec.K_num := by
      rcases c with _ | ⟨s, v⟩
      · simp at hqk
      · cases s with
        | pop k' _ _ =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqk; rcases hqk with ⟨rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, kIdx_lt M k'⟩
        | _ => simp at hqk
    rcases List.mem_cons.mp h8b with rfl | h8b
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hvc_lt t q (by omega) hbd.1
      · exact hvs_lt (t + 1) k S 0 (by omega) hbd.2 (by omega) hA0
    · rcases List.mem_flatMap.mp h8b with ⟨p, hp, h8b⟩
      rcases List.mem_map.mp h8b with ⟨a, ha, rfl⟩
      have hplt : p < S := List.mem_range.mp hp
      have halt : a < spec.A_num := List.mem_range.mp ha
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hvc_lt t q (by omega) hbd.1
      · exact hvs_lt t k (p + 1) a (by omega) hbd.2 (by omega) halt
      · exact hvs_lt (t + 1) k p a (by omega) hbd.2 (by omega) halt
  · -- 8c. clPush
    rcases List.mem_flatMap.mp h8c with ⟨t, ht, h8c⟩
    rcases List.mem_flatMap.mp h8c with ⟨⟨q, k, ap⟩, hqka, h8c⟩
    have htlt : t < T_micro := List.mem_range.mp ht
    rcases List.mem_flatMap.mp hqka with ⟨c, hc, hqka⟩
    have hbd : q < spec.Q_num ∧ k < spec.K_num ∧ ap < spec.A_num := by
      rcases c with _ | ⟨s, v⟩
      · simp at hqka
      · have hs := hstmt_of_ctrl s v hc
        cases s with
        | push k' f q' =>
          simp only [List.mem_singleton, Prod.mk.injEq] at hqka
          rcases hqka with ⟨rfl, rfl, rfl⟩
          exact ⟨ctrlIdx_lt M hc, kIdx_lt M k', optSymIdx_lt M (mem_optSymList_some M (mem_symList_push M hs v))⟩
        | _ => simp at hqka
    rcases List.mem_cons.mp h8c with rfl | h8c
    · refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hvc_lt t q (by omega) hbd.1
      · exact hvs_lt (t + 1) k 0 ap (by omega) hbd.2.1 (by omega) hbd.2.2
    · rcases List.mem_flatMap.mp h8c with ⟨p, hp, h8c⟩
      rcases List.mem_map.mp h8c with ⟨a, ha, rfl⟩
      have hplt : p < S := List.mem_range.mp hp
      have halt : a < spec.A_num := List.mem_range.mp ha
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact hvc_lt t q (by omega) hbd.1
      · exact hvs_lt t k p a (by omega) hbd.2.1 (by omega) halt
      · exact hvs_lt (t + 1) k (p + 1) a (by omega) hbd.2.1 (by omega) halt
  · -- 9. clAcc
    simp only [List.mem_singleton] at h9; subst h9
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl; subst hl
    exact hvs_lt T_micro spec.k1 0 spec.a_out_true (by omega) hk1 (by omega) ha_out

/-- Exact Equivalence of the Cook-Levin Tableau:
`CNFSat (compileSpec (tmToSpec M p_cert) w) ↔ ∃ c, c.length ≤ p_cert.eval w.length ∧ V (pairEnc w c) = true`. -/
theorem tmToSpec_sat_iff (p_cert : Polynomial ℕ) (w : List Bool) :
    CNFSat (compileSpec (tmToSpec M p_cert) w) ↔
      ∃ c : List Bool, c.length ≤ p_cert.eval w.length ∧ V (pairEnc w c) = true := by
  let spec := tmToSpec M p_cert
  change CNFSat (compileSpec spec w) ↔ _
  let T_micro := spec.polyTmicro.eval w.length
  let T1 := T_micro + 1
  let S := spec.polyS.eval w.length
  let S1 := S + 1
  let L_c := spec.polyLc.eval w.length
  let N_in := 2 * w.length + 1 + L_c
  let vc := vCtrl spec.Q_num
  let vs := vStk T1 spec.Q_num spec.K_num S1 spec.A_num
  have hS_eq : S = N_in + T_micro + 1 := by
    show spec.polyS.eval w.length = 2 * w.length + 1 + spec.polyLc.eval w.length + spec.polyTmicro.eval w.length + 1
    simp only [spec, tmToSpec, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hRunOut : ∀ cert : List Bool, cert.length ≤ L_c →
      (microStep M.tm)^[T_micro] (cfgToMicro M.tm (initList M.tm ((pairEnc w cert).map M.inputAlphabet.invFun))) =
        ⟨none, (haltList M.tm [M.outputAlphabet.invFun (V (pairEnc w cert))]).stk⟩ := by
    intro cert hcert
    have hout := M.outputsFun (pairEnc w cert)
    change StateTransition.EvalsToInTime M.tm.step
      (initList M.tm ((pairEnc w cert).map M.inputAlphabet.invFun))
      (some (haltList M.tm ((encodingBoolBool.encode (V (pairEnc w cert))).map M.outputAlphabet.invFun)))
      (M.time.eval (pairEnc w cert).length) at hout
    have henc : (encodingBoolBool.encode (V (pairEnc w cert))).map M.outputAlphabet.invFun =
        [M.outputAlphabet.invFun (V (pairEnc w cert))] := rfl
    rw [henc] at hout
    have hlen_le : (pairEnc w cert).length ≤ N_in := by
      rw [pairEnc_length]; omega
    have htime_le : M.time.eval (pairEnc w cert).length ≤ M.time.eval N_in :=
      polynomial_eval_mono M.time hlen_le
    have hT_ge : hout.toEvalsTo.steps * maxDepth M.tm ≤ T_micro := by
      have h1 : hout.toEvalsTo.steps ≤ M.time.eval N_in := le_trans hout.steps_le_m htime_le
      have h2 : hout.toEvalsTo.steps * maxDepth M.tm ≤ M.time.eval N_in * maxDepth M.tm :=
        Nat.mul_le_mul_right _ h1
      have hTm : T_micro = M.time.eval N_in * maxDepth M.tm + 1 := by
        simp only [T_micro, spec, tmToSpec, N_in, L_c, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
      omega
    exact evalsTo_micro_halt M.tm hout.toEvalsTo.steps T_micro _ _ hout.toEvalsTo.evals_in_steps rfl hT_ge
  have hInitStk_k0 : ∀ (cert : List Bool) (p : ℕ),
      ((cfgToMicro M.tm (initList M.tm ((pairEnc w cert).map M.inputAlphabet.invFun))).stk M.tm.k₀)[p]? =
        ((pairEnc w cert)[p]?).map M.inputAlphabet.invFun := by
    intro cert p
    simp [cfgToMicro, initList]
  have hInitStk_ne : ∀ (cert : List Bool) (k : M.tm.K), k ≠ M.tm.k₀ →
      (cfgToMicro M.tm (initList M.tm ((pairEnc w cert).map M.inputAlphabet.invFun))).stk k = [] := by
    intro cert k hk
    simp [cfgToMicro, initList, hk]
  constructor
  · -- Soundness: `CNFSat → ∃ c, c.length ≤ L_c ∧ V (pairEnc w c) = true`
    rintro ⟨α, hα⟩
    have hclMem : ∀ cl ∈ (compileSpec spec w).2, ∃ l ∈ cl, LitSat α l = true := hα
    -- Extract unit/binary/ternary clause satisfaction helpers
    have hUnit : ∀ v, [(v, false)] ∈ (compileSpec spec w).2 → α v = true := by
      intro v hv
      obtain ⟨l, hl, hsat⟩ := hclMem _ hv
      simp only [List.mem_singleton] at hl; subst hl
      simpa [LitSat] using hsat
    have hAmoCtrl : ∀ t < T1, ∀ q₁ < spec.Q_num, ∀ q₂ < spec.Q_num,
        α (vc t q₁) = true → α (vc t q₂) = true → q₁ = q₂ := by
      intro t ht q₁ hq1 q₂ hq2 h1 h2
      by_contra hne
      have hpair : ∀ a b, a < b → a < spec.Q_num → b < spec.Q_num →
          α (vc t a) = true → α (vc t b) = true → False := by
        intro a b hab ha hb hαa hαb
        have hmem : [(vc t a, true), (vc t b, true)] ∈ (compileSpec spec w).2 := by
          simp only [compileSpec, List.mem_append]
          left; left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
            List.mem_map.mpr ⟨(a, b), List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
              List.mem_filterMap.mpr ⟨b, List.mem_range.mpr hb, by simp [hab]⟩⟩, rfl⟩⟩
        obtain ⟨l, hl, hsat⟩ := hclMem _ hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp [LitSat, hαa, hαb] at hsat
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair q₁ q₂ hlt hq1 hq2 h1 h2
      · exact hpair q₂ q₁ hgt hq2 hq1 h2 h1
    have hAmoStk : ∀ t < T1, ∀ k < spec.K_num, ∀ p < S1, ∀ a₁ < spec.A_num, ∀ a₂ < spec.A_num,
        α (vs t k p a₁) = true → α (vs t k p a₂) = true → a₁ = a₂ := by
      intro t ht k hk p hp a₁ ha1 a₂ ha2 h1 h2
      by_contra hne
      have hpair : ∀ a b, a < b → a < spec.A_num → b < spec.A_num →
          α (vs t k p a) = true → α (vs t k p b) = true → False := by
        intro a b hab ha hb hαa hαb
        have hmem : [(vs t k p a, true), (vs t k p b, true)] ∈ (compileSpec spec w).2 := by
          simp only [compileSpec, List.mem_append]
          left; left; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
            List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
              List.mem_map.mpr ⟨(k, (a, b)), List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
                List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
                  List.mem_filterMap.mpr ⟨b, List.mem_range.mpr hb, by simp [hab]⟩⟩⟩, rfl⟩⟩⟩
        obtain ⟨l, hl, hsat⟩ := hclMem _ hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp [LitSat, hαa, hαb] at hsat
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hpair a₁ a₂ hlt ha1 ha2 h1 h2
      · exact hpair a₂ a₁ hgt ha2 ha1 h2 h1
    -- Extract certificate `c` from `clInitCert`!
    have hCertChoice : ∀ j < L_c,
        α (vs 0 spec.k0 (2 * w.length + 1 + j) 0) = true ∨
        α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_false) = true ∨
        α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true) = true := by
      intro j hj
      have hmem : [(vs 0 spec.k0 (2 * w.length + 1 + j) 0, false),
          (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_false, false),
          (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true, false)] ∈ (compileSpec spec w).2 := by
        simp only [compileSpec, List.mem_append]
        left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩
      obtain ⟨l, hl, hsat⟩ := hclMem _ hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inl (by simpa [LitSat] using hsat)
      · exact Or.inr (Or.inl (by simpa [LitSat] using hsat))
      · exact Or.inr (Or.inr (by simpa [LitSat] using hsat))
    have hCertMono : ∀ j, j + 1 < L_c →
        α (vs 0 spec.k0 (2 * w.length + 1 + j) 0) = true →
        α (vs 0 spec.k0 (2 * w.length + 1 + (j + 1)) 0) = true := by
      intro j hj h0
      have hmem : [(vs 0 spec.k0 (2 * w.length + 1 + j) 0, true),
          (vs 0 spec.k0 (2 * w.length + 1 + j + 1) 0, false)] ∈ (compileSpec spec w).2 := by
        simp only [compileSpec, List.mem_append]
        left; left; left; left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), List.mem_cons_of_mem _ List.mem_cons_self⟩
      obtain ⟨l, hl, hsat⟩ := hclMem _ hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp [LitSat, h0] at hsat
      · simpa [LitSat, Nat.add_assoc] using hsat
    obtain ⟨len, hlen_le, hlen_lt, hlen_ge⟩ :=
      extract_cert_prefix L_c
        (fun j => α (vs 0 spec.k0 (2 * w.length + 1 + j) 0) = true)
        (fun j => α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_false) = true)
        (fun j => α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true) = true)
        hCertChoice hCertMono
    let cert : List Bool := (List.range len).map (fun j => α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true))
    have hc_len : cert.length ≤ L_c := by simp [cert, hlen_le]
    let inp := (pairEnc w cert).map M.inputAlphabet.invFun
    let cfg : ℕ → MicroCfg M.tm := fun t => (microStep M.tm)^[t] (cfgToMicro M.tm (initList M.tm inp))
    -- Main induction on `t ≤ T_micro`: `α` matches `cfg t`!
    have hSim : ∀ t ≤ T_micro,
        α (vc t (ctrlIdx M (cfg t).ctrl)) = true ∧
        ∀ k : M.tm.K, ∀ p < S1, α (vs t (kIdx M k) p (optSymIdx M k ((cfg t).stk k)[p]?)) = true := by
      intro t
      induction t with
      | zero =>
        intro _
        constructor
        · apply hUnit
          simp only [compileSpec, List.mem_append]
          left; left; left; left; left; left; left; left; left; left; left; left
          exact List.mem_singleton_self _
        · intro k p hp
          by_cases hk : k = M.tm.k₀
          · subst hk
            have hstk0 := hInitStk_k0 cert p
            change α (vs 0 spec.k0 p (optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[p]?)) = true
            rw [hstk0]
            by_cases hp1 : p < 2 * w.length
            · rcases Nat.even_or_odd' p with ⟨i, rfl | rfl⟩
              · have hilt : i < w.length := by omega
                rw [pairEnc_getElem?_two_mul w cert hilt, Option.map_some]
                apply hUnit
                simp only [compileSpec, List.mem_append]
                left; left; left; left; left; left; left; left; left; left; right
                exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hilt, List.mem_cons_self⟩)
              · have hilt : i < w.length := by omega
                rw [pairEnc_getElem?_two_mul_succ w cert hilt, Option.map_some]
                apply hUnit
                simp only [compileSpec, List.mem_append]
                left; left; left; left; left; left; left; left; left; left; right
                refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hilt, ?_⟩)
                simp only [List.getElem?_eq_getElem hilt, Option.getD_some]
                cases (w[i]'hilt)
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ List.mem_cons_self
            · by_cases hp2 : p = 2 * w.length
              · subst hp2
                rw [pairEnc_getElem?_delim w cert, Option.map_some]
                apply hUnit
                simp only [compileSpec, List.mem_append]
                left; left; left; left; left; left; left; left; left; left; right
                exact List.mem_cons_self
              · by_cases hp3 : p < N_in
                · have hj : p - (2 * w.length + 1) < L_c := by omega
                  set j := p - (2 * w.length + 1)
                  have hpeq : p = 2 * w.length + 1 + j := by omega
                  rw [hpeq, pairEnc_getElem?_cert w cert j]
                  by_cases hjlen : j < len
                  · have hget : cert[j]? = some (α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true)) := by
                      simp [cert, hjlen]
                    rw [hget, Option.map_some]
                    obtain ⟨_, h12⟩ := hlen_lt j hjlen
                    cases hbit : α (vs 0 spec.k0 (2 * w.length + 1 + j) spec.a_in_true)
                    · rcases h12 with hf | ht
                      · simpa [spec, tmToSpec] using hf
                      · rw [hbit] at ht; cases ht
                    · simpa [spec, tmToSpec] using hbit
                  · have hget : cert[j]? = none := List.getElem?_eq_none (by simp [cert]; omega)
                    rw [hget, Option.map_none, optSymIdx_none]
                    exact hlen_ge j (by omega) hj
                · have hget : (pairEnc w cert)[p]? = none :=
                    List.getElem?_eq_none (by rw [pairEnc_length]; omega)
                  rw [hget, Option.map_none, optSymIdx_none]
                  set j := p - N_in
                  have hpeq : p = N_in + j := by omega
                  rw [hpeq]
                  apply hUnit
                  simp only [compileSpec, List.mem_append]
                  left; left; left; left; left; left; left; left; right
                  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
          · have hnil := hInitStk_ne cert k hk
            change α (vs 0 (kIdx M k) p (optSymIdx M k ((cfgToMicro M.tm (initList M.tm inp)).stk k)[p]?)) = true
            rw [hnil, List.getElem?_nil, optSymIdx_none]
            apply hUnit
            simp only [compileSpec, List.mem_append]
            left; left; left; left; left; left; left; left; left; left; left; right
            refine List.mem_flatMap.mpr ⟨kIdx M k, List.mem_filter.mpr ⟨List.mem_range.mpr (kIdx_lt M k),
              decide_eq_true (fun heq => hk (kIdx_inj M heq))⟩, ?_⟩
            exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨hctrl_t, hstk_t⟩ := ih (by omega)
        obtain ⟨hctrl_mem, hstk_mem⟩ := microRun_closed M inp t
        have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
        have hNoRead : ∀ q', (ctrlIdx M (cfg t).ctrl, q') ∈ spec.ctrlNoRead → α (vc (t + 1) q') = true := by
          intro q' hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vc (t + 1) q', false)] ∈ (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨(_, q'), hmem, rfl⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simpa [LitSat] using hsat
        have hRead : ∀ k' a q', α (vs t (kIdx M k') 0 a) = true →
            (ctrlIdx M (cfg t).ctrl, (kIdx M k', (a, q'))) ∈ spec.ctrlRead → α (vc (t + 1) q') = true := by
          intro k' a q' ha hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs t (kIdx M k') 0 a, true), (vc (t + 1) q', false)] ∈
              (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; left; left; left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨(_, (_, (_, q'))), hmem, rfl⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simp [LitSat, ha] at hsat
          · simpa [LitSat] using hsat
        have hStay : ∀ k p a, p < S1 → a < spec.A_num → α (vs t (kIdx M k) p a) = true →
            (ctrlIdx M (cfg t).ctrl, kIdx M k) ∈ spec.stkStay → α (vs (t + 1) (kIdx M k) p a) = true := by
          intro k p a hp ha hαa hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs t (kIdx M k) p a, true),
              (vs (t + 1) (kIdx M k) p a, false)] ∈ (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; left; left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
                List.mem_flatMap.mpr ⟨(_, _), hmem, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simp [LitSat, hαa] at hsat
          · simpa [LitSat] using hsat
        have hPopS : ∀ k, (ctrlIdx M (cfg t).ctrl, kIdx M k) ∈ spec.stkPop →
            α (vs (t + 1) (kIdx M k) S 0) = true := by
          intro k hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs (t + 1) (kIdx M k) S 0, false)] ∈
              (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨(_, _), hmem, List.mem_cons_self⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simpa [LitSat] using hsat
        have hPopP : ∀ k p a, p < S → a < spec.A_num → α (vs t (kIdx M k) (p + 1) a) = true →
            (ctrlIdx M (cfg t).ctrl, kIdx M k) ∈ spec.stkPop → α (vs (t + 1) (kIdx M k) p a) = true := by
          intro k p a hp ha hαa hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs t (kIdx M k) (p + 1) a, true),
              (vs (t + 1) (kIdx M k) p a, false)] ∈ (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨(_, _), hmem, List.mem_cons_of_mem _ (
                List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
                  List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩)⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simp [LitSat, hαa] at hsat
          · simpa [LitSat] using hsat
        have hPush0 : ∀ k ap, (ctrlIdx M (cfg t).ctrl, (kIdx M k, ap)) ∈ spec.stkPush →
            α (vs (t + 1) (kIdx M k) 0 ap) = true := by
          intro k ap hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs (t + 1) (kIdx M k) 0 ap, false)] ∈
              (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨(_, (_, _)), hmem, List.mem_cons_self⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simpa [LitSat] using hsat
        have hPushP : ∀ k ap p a, p < S → a < spec.A_num → α (vs t (kIdx M k) p a) = true →
            (ctrlIdx M (cfg t).ctrl, (kIdx M k, ap)) ∈ spec.stkPush →
            α (vs (t + 1) (kIdx M k) (p + 1) a) = true := by
          intro k ap p a hp ha hαa hmem
          have hcl : [(vc t (ctrlIdx M (cfg t).ctrl), true), (vs t (kIdx M k) p a, true),
              (vs (t + 1) (kIdx M k) (p + 1) a, false)] ∈ (compileSpec spec w).2 := by
            simp only [compileSpec, List.mem_append]
            left; right
            exact List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (by omega),
              List.mem_flatMap.mpr ⟨(_, (_, _)), hmem, List.mem_cons_of_mem _ (
                List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
                  List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩⟩)⟩⟩
          obtain ⟨l, hl, hsat⟩ := hclMem _ hcl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          · simp [LitSat, hctrl_t] at hsat
          · simp [LitSat, hαa] at hsat
          · simpa [LitSat] using hsat
        have hstay_all : (∀ k, (ctrlIdx M (cfg t).ctrl, kIdx M k) ∈ spec.stkStay) →
            ((microStep M.tm (cfg t)).stk = (cfg t).stk) →
            ∀ k p, p < S1 → α (vs (t + 1) (kIdx M k) p (optSymIdx M k ((microStep M.tm (cfg t)).stk k)[p]?)) = true := by
          intro hst heqs k p hp
          rw [heqs]
          exact hStay k p _ hp (optSymIdx_lt M (mem_optSymList_getElem? M (hstk_mem k) p)) (hstk_t k p hp) (hst k)
        rw [hcfg_succ]
        rcases hc : (cfg t).ctrl with _ | ⟨s, v⟩
        · constructor
          · simp only [microStep, hc]
            exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
          · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
              List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
        · cases s with
          | push k' f q' =>
            constructor
            · simp only [microStep, hc]
              exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
            · intro k p hp
              simp only [microStep, hc]
              by_cases hk : k = k'
              · subst hk
                simp only [Function.update_self]
                have hpushMem : (ctrlIdx M (cfg t).ctrl, (kIdx M k, optSymIdx M k (some (f v)))) ∈ spec.stkPush :=
                  List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩
                cases p with
                | zero => simpa using hPush0 k _ hpushMem
                | succ p =>
                  simp only [List.getElem?_cons_succ]
                  exact hPushP k _ p _ (by omega)
                    (optSymIdx_lt M (mem_optSymList_getElem? M (hstk_mem k) p)) (hstk_t k p (by omega)) hpushMem
              · rw [Function.update_of_ne hk]
                exact hStay k p _ hp (optSymIdx_lt M (mem_optSymList_getElem? M (hstk_mem k) p))
                  (hstk_t k p hp) (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                    List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc, hk]⟩⟩)
          | peek k' f q' =>
            constructor
            · simp only [microStep, hc]
              have hhead : ((cfg t).stk k').head? = ((cfg t).stk k')[0]? := List.head?_eq_getElem?
              rw [hhead]
              exact hRead k' _ _ (hstk_t k' 0 (by omega))
                (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by
                  rw [hc]
                  exact List.mem_map.mpr ⟨_, mem_optSymList_getElem? M (hstk_mem k') 0, rfl⟩⟩)
            · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
          | pop k' f q' =>
            constructor
            · simp only [microStep, hc]
              have hhead : ((cfg t).stk k').head? = ((cfg t).stk k')[0]? := List.head?_eq_getElem?
              rw [hhead]
              exact hRead k' _ _ (hstk_t k' 0 (by omega))
                (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by
                  rw [hc]
                  exact List.mem_map.mpr ⟨_, mem_optSymList_getElem? M (hstk_mem k') 0, rfl⟩⟩)
            · intro k p hp
              simp only [microStep, hc]
              by_cases hk : k = k'
              · subst hk
                simp only [Function.update_self]
                have hpopMem : (ctrlIdx M (cfg t).ctrl, kIdx M k) ∈ spec.stkPop :=
                  List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩
                by_cases hpS : p = S
                · subst hpS
                  have hlen_t : ((cfg t).stk k).length ≤ N_in + t := by
                    have h1 : ((cfg t).stk k).length ≤ ((cfgToMicro M.tm (initList M.tm inp)).stk k).length + t :=
                      microRun_stk_length_le M.tm (cfgToMicro M.tm (initList M.tm inp)) t k
                    have h2 : ((cfgToMicro M.tm (initList M.tm inp)).stk k).length ≤ inp.length := by
                      by_cases hk0 : k = M.tm.k₀
                      · subst hk0; simp [cfgToMicro, initList]
                      · simp [cfgToMicro, initList, hk0]
                    have h3 : inp.length ≤ N_in := by simp [inp, pairEnc_length]; omega
                    omega
                  have hnone : (((cfg t).stk k).tail)[S]? = none := by
                    apply List.getElem?_eq_none
                    have : ((cfg t).stk k).tail.length ≤ ((cfg t).stk k).length := by cases (cfg t).stk k <;> simp
                    omega
                  rw [hnone, optSymIdx_none]
                  exact hPopS k hpopMem
                · have htail : (((cfg t).stk k).tail)[p]? = ((cfg t).stk k)[p + 1]? := by
                    cases (cfg t).stk k <;> simp
                  rw [htail]
                  have hp_lt_S : p < S := by dsimp only [S1] at hp; omega
                  exact hPopP k p _ hp_lt_S
                    (optSymIdx_lt M (mem_optSymList_getElem? M (hstk_mem k) (p + 1)))
                    (hstk_t k (p + 1) (by omega)) hpopMem
              · rw [Function.update_of_ne hk]
                exact hStay k p _ hp (optSymIdx_lt M (mem_optSymList_getElem? M (hstk_mem k) p))
                  (hstk_t k p hp) (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                    List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc, hk]⟩⟩)
          | load f q' =>
            constructor
            · simp only [microStep, hc]
              exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
            · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
          | branch p q₁' q₂' =>
            constructor
            · simp only [microStep, hc]
              exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
            · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
          | goto f =>
            constructor
            · simp only [microStep, hc]
              exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
            · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
          | halt =>
            constructor
            · simp only [microStep, hc]
              exact hNoRead _ (List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem, by simp [hc]⟩)
            · exact hstay_all (fun k => List.mem_flatMap.mpr ⟨(cfg t).ctrl, hctrl_mem,
                List.mem_flatMap.mpr ⟨k, mem_kList M k, by simp [hc]⟩⟩) (by simp [microStep, hc])
    -- Apply `hSim` at `t = T_micro`, compare with `clAcc` and `hRunOut`!
    refine ⟨cert, hc_len, ?_⟩
    have hAcc : α (vs T_micro spec.k1 0 spec.a_out_true) = true := by
      apply hUnit
      simp only [compileSpec, List.mem_append]
      right; exact List.mem_singleton_self _
    have hFin := (hSim T_micro le_rfl).2 M.tm.k₁ 0 (by omega)
    have hOutEq : cfg T_micro = ⟨none, (haltList M.tm [M.outputAlphabet.invFun (V (pairEnc w cert))]).stk⟩ :=
      hRunOut cert hc_len
    rw [hOutEq] at hFin
    simp only [haltList, ↓reduceDIte] at hFin
    have ha_eq : spec.a_out_true = optSymIdx M M.tm.k₁ (some (M.outputAlphabet.invFun (V (pairEnc w cert)))) :=
      hAmoStk T_micro (by omega) spec.k1 (kIdx_lt M M.tm.k₁) 0 (by omega)
        spec.a_out_true (optSymIdx_lt M (mem_optSymList_some M (mem_symList_k1 M true)))
        _ (optSymIdx_lt M (mem_optSymList_some M (mem_symList_k1 M _)))
        hAcc hFin
    have hsym_eq : some (M.outputAlphabet.invFun true) = some (M.outputAlphabet.invFun (V (pairEnc w cert))) :=
      optSymIdx_inj M (mem_optSymList_some M (mem_symList_k1 M true))
        (mem_optSymList_some M (mem_symList_k1 M _)) ha_eq
    exact (M.outputAlphabet.symm.injective (Option.some.inj hsym_eq)).symm
  · -- Completeness: `∃ cert, cert.length ≤ L_c ∧ V (pairEnc w cert) = true → CNFSat`
    rintro ⟨cert, hc_len, hVtrue⟩
    change cert.length ≤ L_c at hc_len
    let inp := (pairEnc w cert).map M.inputAlphabet.invFun
    let cfg : ℕ → MicroCfg M.tm := fun t => (microStep M.tm)^[t] (cfgToMicro M.tm (initList M.tm inp))
    let α : ℕ → Bool := fun x =>
      decide ((∃ t < T1, x = vc t (ctrlIdx M (cfg t).ctrl)) ∨
        (∃ t < T1, ∃ k : M.tm.K, ∃ p < S1, x = vs t (kIdx M k) p (optSymIdx M k ((cfg t).stk k)[p]?)))
    have hα_vc : ∀ t < T1, ∀ q < spec.Q_num,
        α (vCtrl spec.Q_num t q) = true ↔ q = ctrlIdx M (cfg t).ctrl := by
      intro t ht q hq
      simp only [α, decide_eq_true_eq]
      constructor
      · rintro (⟨t', ht', heq⟩ | ⟨t', _, k', p', _, heq⟩)
        · obtain ⟨rfl, rfl⟩ := vCtrl_inj hq (ctrlIdx_lt M (microRun_closed M inp t').1) heq
          rfl
        · exact absurd heq (vCtrl_ne_vStk ht hq)
      · rintro rfl; exact Or.inl ⟨t, ht, rfl⟩
    have hα_vs : ∀ t < T1, ∀ k : M.tm.K, ∀ p < S1, ∀ a < spec.A_num,
        α (vStk (spec.polyTmicro.eval w.length + 1) spec.Q_num spec.K_num
          (spec.polyS.eval w.length + 1) spec.A_num t (kIdx M k) p a) = true ↔
          a = optSymIdx M k ((cfg t).stk k)[p]? := by
      intro t ht k p hp a ha
      simp only [α, decide_eq_true_eq]
      constructor
      · rintro (⟨t', ht', heq⟩ | ⟨t', ht', k', p', hp', heq⟩)
        · exact absurd heq.symm (vCtrl_ne_vStk ht' (ctrlIdx_lt M (microRun_closed M inp t').1))
        · obtain ⟨rfl, hk_eq, rfl, rfl⟩ := vStk_inj (kIdx_lt M k) (kIdx_lt M k') hp hp' ha
            (optSymIdx_lt M (mem_optSymList_getElem? M ((microRun_closed M inp t').2 k') p')) heq
          have hkk : k = k' := kIdx_inj M hk_eq
          subst hkk; rfl
      · rintro rfl; exact Or.inr ⟨t, ht, k, p, hp, rfl⟩
    have hk_of_lt : ∀ k < spec.K_num, ∃ k' : M.tm.K, kIdx M k' = k := by
      intro k hk
      refine ⟨(kList M)[k]'hk, ?_⟩
      have hnodup : (kList M).Nodup := by
        let : Fintype M.tm.K := M.tm.kFin
        exact Finset.nodup_toList _
      have hget := List.getElem_idxOf (kIdx_lt M ((kList M)[k]'hk))
      exact (List.Nodup.getElem_inj_iff hnodup).mp hget
    have hA0 : 0 < spec.A_num := by
      change 0 < A_num M; rw [← optSymIdx_none M M.tm.k₀]; exact optSymIdx_lt M (mem_optSymList_none M M.tm.k₀)
    have hq_init : spec.q_init < spec.Q_num :=
      ctrlIdx_lt M (mem_ctrlList_some M (mem_stmtList_main M M.tm.main))
    have ha_f : spec.a_in_false < spec.A_num := optSymIdx_lt M (mem_optSymList_some M (mem_symList_k0 M _))
    have ha_t : spec.a_in_true < spec.A_num := optSymIdx_lt M (mem_optSymList_some M (mem_symList_k0 M _))
    have ha_out : spec.a_out_true < spec.A_num := optSymIdx_lt M (mem_optSymList_some M (mem_symList_k1 M true))
    refine ⟨α, fun cl hcl => ?_⟩
    simp only [compileSpec, List.mem_append] at hcl
    rcases hcl with (((((((((((h1 | h2) | h3) | h4) | h5) | h6a) | h6b) | h7a) | h7b) | h8a) | h8b) | h8c) | h9
    · -- 1. clInitCtrl
      simp only [List.mem_singleton] at h1; subst h1
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
      exact (hα_vc 0 (by omega) spec.q_init hq_init).mpr rfl
    · -- 2. clInitNonK0
      rcases List.mem_flatMap.mp h2 with ⟨k, hk, h2⟩
      rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      have hkf := List.mem_filter.mp hk
      obtain ⟨k', rfl⟩ := hk_of_lt k (List.mem_range.mp hkf.1)
      have hkne : k' ≠ M.tm.k₀ := fun h => of_decide_eq_true hkf.2 (by rw [h])
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
      refine (hα_vs 0 (by omega) k' p (List.mem_range.mp hp) 0 hA0).mpr ?_
      change 0 = optSymIdx M k' ((cfgToMicro M.tm (initList M.tm inp)).stk k')[p]?
      rw [hInitStk_ne cert k' hkne, List.getElem?_nil, optSymIdx_none]
    · -- 3. clInitW
      rcases List.mem_cons.mp h3 with rfl | h3a
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
        refine (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length) (by omega) spec.a_in_false ha_f).mpr ?_
        change spec.a_in_false = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length]?
        rw [hInitStk_k0, pairEnc_getElem?_delim w cert, Option.map_some]; rfl
      · rcases List.mem_flatMap.mp h3a with ⟨i, hi, h3a⟩
        have hilt : i < w.length := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3a
        rcases h3a with rfl | rfl
        · refine ⟨_, List.mem_singleton_self _, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          refine (hα_vs 0 (by omega) M.tm.k₀ (2 * i) (by omega) spec.a_in_true ha_t).mpr ?_
          change spec.a_in_true = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * i]?
          rw [hInitStk_k0, pairEnc_getElem?_two_mul w cert hilt, Option.map_some]; rfl
        · refine ⟨_, List.mem_singleton_self _, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          have ha : (if w[i]?.getD false then spec.a_in_true else spec.a_in_false) < spec.A_num := by
            split_ifs <;> assumption
          refine (hα_vs 0 (by omega) M.tm.k₀ (2 * i + 1) (by omega) _ ha).mpr ?_
          change _ = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * i + 1]?
          rw [hInitStk_k0, pairEnc_getElem?_two_mul_succ w cert hilt, Option.map_some,
            List.getElem?_eq_getElem hilt, Option.getD_some]
          cases (w[i]'hilt) <;> rfl
    · -- 4. clInitCert
      rcases List.mem_flatMap.mp h4 with ⟨j, hj, h4⟩
      have hjlt : j < L_c := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl
      · cases hcj : cert[j]? with
        | none =>
          refine ⟨_, List.mem_cons_self, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          refine (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length + 1 + j) (by omega) 0 hA0).mpr ?_
          change 0 = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length + 1 + j]?
          rw [hInitStk_k0, pairEnc_getElem?_cert w cert j, hcj, Option.map_none, optSymIdx_none]
        | some b =>
          cases b
          · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
            simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
            refine (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length + 1 + j) (by omega) spec.a_in_false ha_f).mpr ?_
            change spec.a_in_false = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length + 1 + j]?
            rw [hInitStk_k0, pairEnc_getElem?_cert w cert j, hcj, Option.map_some]; rfl
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
            refine (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length + 1 + j) (by omega) spec.a_in_true ha_t).mpr ?_
            change spec.a_in_true = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length + 1 + j]?
            rw [hInitStk_k0, pairEnc_getElem?_cert w cert j, hcj, Option.map_some]; rfl
      · by_cases hjc : j < cert.length
        · refine ⟨_, List.mem_cons_self, ?_⟩
          simp only [LitSat, ↓reduceIte, Bool.not_eq_true']
          cases hval : α (vs 0 spec.k0 (2 * w.length + 1 + j) 0)
          · rfl
          · exfalso
            have heq := (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length + 1 + j) (by omega) 0 hA0).mp hval
            change 0 = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length + 1 + j]? at heq
            rw [hInitStk_k0, pairEnc_getElem?_cert w cert j, List.getElem?_eq_getElem hjc, Option.map_some,
              ← optSymIdx_none M M.tm.k₀] at heq
            have hnone := optSymIdx_inj M (mem_optSymList_none M M.tm.k₀)
              (mem_optSymList_some M (mem_symList_k0 M _)) heq
            cases hnone
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          refine (hα_vs 0 (by omega) M.tm.k₀ (2 * w.length + 1 + j + 1) (by omega) 0 hA0).mpr ?_
          change 0 = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[2 * w.length + 1 + j + 1]?
          rw [hInitStk_k0, Nat.add_assoc, pairEnc_getElem?_cert w cert (j + 1),
            List.getElem?_eq_none (by omega), Option.map_none, optSymIdx_none]
    · -- 5. clInitTail
      rcases List.mem_map.mp h5 with ⟨j, hj, rfl⟩
      have hjlt : j < T_micro + 2 := List.mem_range.mp hj
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
      refine (hα_vs 0 (by omega) M.tm.k₀ (N_in + j) (by omega) 0 hA0).mpr ?_
      change 0 = optSymIdx M M.tm.k₀ ((cfgToMicro M.tm (initList M.tm inp)).stk M.tm.k₀)[N_in + j]?
      rw [hInitStk_k0, List.getElem?_eq_none (by rw [pairEnc_length]; omega), Option.map_none, optSymIdx_none]
    · -- 6a. clAmoCtrl
      rcases List.mem_flatMap.mp h6a with ⟨t, ht, h6a⟩
      rcases List.mem_map.mp h6a with ⟨⟨q₁, q₂⟩, hqq, rfl⟩
      have htlt : t < T1 := List.mem_range.mp ht
      rcases List.mem_flatMap.mp hqq with ⟨q₁', hq1, hqq⟩
      rcases List.mem_filterMap.mp hqq with ⟨q₂', hq2, hsome⟩
      split_ifs at hsome with hlt
      rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, rfl⟩
      cases h1 : α (vCtrl spec.Q_num t q₁')
      · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [LitSat, ↓reduceIte, Bool.not_eq_true']
        cases h2 : α (vCtrl spec.Q_num t q₂')
        · rfl
        · exfalso
          have e1 := (hα_vc t htlt q₁' (List.mem_range.mp hq1)).mp h1
          have e2 := (hα_vc t htlt q₂' (List.mem_range.mp hq2)).mp h2
          omega
    · -- 6b. clAmoStk
      rcases List.mem_flatMap.mp h6b with ⟨t, ht, h6b⟩
      rcases List.mem_flatMap.mp h6b with ⟨p, hp, h6b⟩
      rcases List.mem_map.mp h6b with ⟨⟨k, a₁, a₂⟩, hkaa, rfl⟩
      have htlt : t < T1 := List.mem_range.mp ht
      have hplt : p < S1 := List.mem_range.mp hp
      rcases List.mem_flatMap.mp hkaa with ⟨k', hk', hkaa⟩
      rcases List.mem_flatMap.mp hkaa with ⟨a₁', ha1, hkaa⟩
      rcases List.mem_filterMap.mp hkaa with ⟨a₂', ha2, hsome⟩
      split_ifs at hsome with hlt
      rcases Prod.mk.inj (Option.some.inj hsome) with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      obtain ⟨kk, rfl⟩ := hk_of_lt k' (List.mem_range.mp hk')
      cases h1 : α (vs t (kIdx M kk) p a₁')
      · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [LitSat, ↓reduceIte, Bool.not_eq_true']
        cases h2 : α (vs t (kIdx M kk) p a₂')
        · rfl
        · exfalso
          have e1 := (hα_vs t htlt kk p hplt a₁' (List.mem_range.mp ha1)).mp h1
          have e2 := (hα_vs t htlt kk p hplt a₂' (List.mem_range.mp ha2)).mp h2
          omega
    · -- 7a. clCtrlNoRead
      rcases List.mem_flatMap.mp h7a with ⟨t, ht, h7a⟩
      rcases List.mem_map.mp h7a with ⟨⟨q₁, q₂⟩, hqq, rfl⟩
      have htlt : t < T_micro := List.mem_range.mp ht
      cases h1 : α (vCtrl spec.Q_num t q₁)
      · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_flatMap.mp hqq with ⟨c', hc', hqq⟩
        have hq1_eq_c : q₁ = ctrlIdx M c' := by
          rcases c' with _ | ⟨s, v⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
          · cases s <;> dsimp only at hqq
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
            · cases hqq
            · cases hqq
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; exact hqq.1
        have hq1_lt : q₁ < spec.Q_num := hq1_eq_c ▸ ctrlIdx_lt M hc'
        have hq1_eq := (hα_vc t (by omega) q₁ hq1_lt).mp h1
        have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
        have hceq : c' = (cfg t).ctrl := ctrlIdx_inj M hc' (microRun_closed M inp t).1 (hq1_eq_c.symm.trans hq1_eq)
        have hcfgt : cfg t = ⟨c', (cfg t).stk⟩ := MicroCfg.eq_of_ctrl hceq.symm
        have hq2_eq : q₂ = ctrlIdx M (cfg (t + 1)).ctrl := by
          rw [hcfg_succ, hcfgt]
          rcases c' with _ | ⟨s, v⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
          · cases s <;> dsimp only at hqq
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
            · cases hqq
            · cases hqq
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqq; rw [hqq.2]; rfl
        rw [hq2_eq]
        exact (hα_vc (t + 1) (by omega) _ (ctrlIdx_lt M (microRun_closed M inp (t + 1)).1)).mpr rfl
    · -- 7b. clCtrlRead
      rcases List.mem_flatMap.mp h7b with ⟨t, ht, h7b⟩
      rcases List.mem_map.mp h7b with ⟨⟨q₁, k, a, q₂⟩, hqkaq, rfl⟩
      have htlt : t < T_micro := List.mem_range.mp ht
      cases h1 : α (vCtrl spec.Q_num t q₁)
      · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
      · cases h2 : α (vs t k 0 a)
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h2⟩
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_flatMap.mp hqkaq with ⟨c', hc', hqkaq⟩
          have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
          have hq2_eq : q₂ = ctrlIdx M (cfg (t + 1)).ctrl := by
            rcases c' with _ | ⟨s, v⟩
            · simp at hqkaq
            · cases s with
              | peek k' f q' =>
                rcases List.mem_map.mp hqkaq with ⟨o, ho, heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, h3'⟩; rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
                have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
                have hoeq := optSymIdx_inj M ho (mem_optSymList_getElem? M ((microRun_closed M inp t).2 k') 0)
                  ((hα_vs t (by omega) k' 0 (by omega) _ (optSymIdx_lt M ho)).mp h2)
                have hcfgt : cfg t = ⟨some (.peek k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl hceq.symm
                rw [hcfg_succ, hcfgt]
                simp only [microStep, List.head?_eq_getElem?]
                rw [← hoeq]
              | pop k' f q' =>
                rcases List.mem_map.mp hqkaq with ⟨o, ho, heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, h3'⟩; rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
                have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
                have hoeq := optSymIdx_inj M ho (mem_optSymList_getElem? M ((microRun_closed M inp t).2 k') 0)
                  ((hα_vs t (by omega) k' 0 (by omega) _ (optSymIdx_lt M ho)).mp h2)
                have hcfgt : cfg t = ⟨some (.pop k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl hceq.symm
                rw [hcfg_succ, hcfgt]
                simp only [microStep, List.head?_eq_getElem?]
                rw [← hoeq]
              | _ => simp at hqkaq
          rw [hq2_eq]
          exact (hα_vc (t + 1) (by omega) _ (ctrlIdx_lt M (microRun_closed M inp (t + 1)).1)).mpr rfl
    · -- 8a. clStay
      rcases List.mem_flatMap.mp h8a with ⟨t, ht, h8a⟩
      rcases List.mem_flatMap.mp h8a with ⟨p, hp, h8a⟩
      rcases List.mem_flatMap.mp h8a with ⟨⟨q, k⟩, hqk, h8a⟩
      rcases List.mem_map.mp h8a with ⟨a, ha, rfl⟩
      have htlt : t < T_micro := List.mem_range.mp ht
      have hplt : p < S1 := List.mem_range.mp hp
      have halt : a < spec.A_num := List.mem_range.mp ha
      cases h1 : α (vCtrl spec.Q_num t q)
      · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
      · cases h2 : α (vs t k p a)
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h2⟩
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_flatMap.mp hqk with ⟨c', hc', hqk⟩
          rcases List.mem_flatMap.mp hqk with ⟨k', _, hqk⟩
          have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
          have hqk_eq : q = ctrlIdx M c' ∧ k = kIdx M k' ∧
              ∀ St : (k : M.tm.K) → List (M.tm.Γ k), (microStep M.tm ⟨c', St⟩).stk k' = St k' := by
            rcases c' with _ | ⟨s, v⟩
            · simp only [List.mem_singleton, Prod.mk.injEq] at hqk
              exact ⟨hqk.1, hqk.2, fun _ => rfl⟩
            · cases s with
              | push k'' _ _ =>
                dsimp only at hqk
                split_ifs at hqk with hkk
                · simp at hqk
                · simp only [List.mem_singleton, Prod.mk.injEq] at hqk
                  exact ⟨hqk.1, hqk.2, fun _ => by simp [microStep, Function.update_of_ne hkk]⟩
              | pop k'' _ _ =>
                dsimp only at hqk
                split_ifs at hqk with hkk
                · simp at hqk
                · simp only [List.mem_singleton, Prod.mk.injEq] at hqk
                  exact ⟨hqk.1, hqk.2, fun _ => by simp [microStep, Function.update_of_ne hkk]⟩
              | _ =>
                simp only [List.mem_singleton, Prod.mk.injEq] at hqk
                exact ⟨hqk.1, hqk.2, fun _ => rfl⟩
          rcases hqk_eq with ⟨rfl, rfl, hstkeq⟩
          have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
          have haeq := (hα_vs t (by omega) k' p hplt a halt).mp h2
          have hcfgt : cfg t = ⟨c', (cfg t).stk⟩ := MicroCfg.eq_of_ctrl hceq.symm
          refine (hα_vs (t + 1) (by omega) k' p hplt a halt).mpr ?_
          rw [hcfg_succ, hcfgt, hstkeq]
          exact haeq
    · -- 8b. clPop
      rcases List.mem_flatMap.mp h8b with ⟨t, ht, h8b⟩
      rcases List.mem_flatMap.mp h8b with ⟨⟨q, k⟩, hqk, h8b⟩
      have htlt : t < T_micro := List.mem_range.mp ht
      rcases List.mem_flatMap.mp hqk with ⟨c', hc', hqk⟩
      have hpop_eq : ∃ (k' : M.tm.K) (f : M.tm.σ → Option (M.tm.Γ k') → M.tm.σ) (q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ),
          c' = some (.pop k' f q', v) ∧ q = ctrlIdx M c' ∧ k = kIdx M k' := by
        rcases c' with _ | ⟨s, v⟩
        · simp at hqk
        · cases s with
          | pop k' f q' =>
            simp only [List.mem_singleton, Prod.mk.injEq] at hqk
            exact ⟨k', f, q', v, rfl, hqk.1, hqk.2⟩
          | _ => simp at hqk
      obtain ⟨k', f, q', v, hc'eq, rfl, rfl⟩ := hpop_eq
      have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
      rcases List.mem_cons.mp h8b with rfl | h8b
      · cases h1 : α (vCtrl spec.Q_num t (ctrlIdx M c'))
        · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
          have hcfgt : cfg t = ⟨some (.pop k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl (hceq.symm.trans hc'eq)
          refine (hα_vs (t + 1) (by omega) k' S (by omega) 0 hA0).mpr ?_
          rw [hcfg_succ, hcfgt]
          simp only [microStep, Function.update_self]
          have hlen_t : ((cfg t).stk k').length ≤ N_in + t := by
            have h1' : ((cfg t).stk k').length ≤ ((cfgToMicro M.tm (initList M.tm inp)).stk k').length + t :=
              microRun_stk_length_le M.tm (cfgToMicro M.tm (initList M.tm inp)) t k'
            have h2' : ((cfgToMicro M.tm (initList M.tm inp)).stk k').length ≤ inp.length := by
              by_cases hk0 : k' = M.tm.k₀
              · subst hk0; simp [cfgToMicro, initList]
              · simp [cfgToMicro, initList, hk0]
            have h3' : inp.length ≤ N_in := by simp [inp, pairEnc_length]; omega
            omega
          have hnone : (((cfg t).stk k').tail)[S]? = none := by
            apply List.getElem?_eq_none
            have : ((cfg t).stk k').tail.length ≤ ((cfg t).stk k').length := by cases (cfg t).stk k' <;> simp
            omega
          rw [hnone, optSymIdx_none]
      · rcases List.mem_flatMap.mp h8b with ⟨p, hp, h8b⟩
        rcases List.mem_map.mp h8b with ⟨a, ha, rfl⟩
        have hplt : p < S := List.mem_range.mp hp
        have halt : a < spec.A_num := List.mem_range.mp ha
        cases h1 : α (vCtrl spec.Q_num t (ctrlIdx M c'))
        · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
        · cases h2 : α (vs t (kIdx M k') (p + 1) a)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h2⟩
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
            have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
            have haeq := (hα_vs t (by omega) k' (p + 1) (by omega) a halt).mp h2
            have hcfgt : cfg t = ⟨some (.pop k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl (hceq.symm.trans hc'eq)
            refine (hα_vs (t + 1) (by omega) k' p (by omega) a halt).mpr ?_
            rw [hcfg_succ, hcfgt]
            simp only [microStep, Function.update_self]
            have htail : (((cfg t).stk k').tail)[p]? = ((cfg t).stk k')[p + 1]? := by cases (cfg t).stk k' <;> simp
            rw [htail]
            exact haeq
    · -- 8c. clPush
      rcases List.mem_flatMap.mp h8c with ⟨t, ht, h8c⟩
      rcases List.mem_flatMap.mp h8c with ⟨⟨q, k, ap⟩, hqka, h8c⟩
      have htlt : t < T_micro := List.mem_range.mp ht
      rcases List.mem_flatMap.mp hqka with ⟨c', hc', hqka⟩
      have hpush_eq : ∃ (k' : M.tm.K) (f : M.tm.σ → M.tm.Γ k') (q' : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ),
          c' = some (.push k' f q', v) ∧ q = ctrlIdx M c' ∧ k = kIdx M k' ∧ ap = optSymIdx M k' (some (f v)) := by
        rcases c' with _ | ⟨s, v⟩
        · simp at hqka
        · cases s with
          | push k' f q' =>
            simp only [List.mem_singleton, Prod.mk.injEq] at hqka
            exact ⟨k', f, q', v, rfl, hqka.1, hqka.2.1, hqka.2.2⟩
          | _ => simp at hqka
      obtain ⟨k', f, q', v, hc'eq, rfl, rfl, rfl⟩ := hpush_eq
      have hcfg_succ : cfg (t + 1) = microStep M.tm (cfg t) := Function.iterate_succ_apply' _ _ _
      have hs_mem : TM2.Stmt.push k' f q' ∈ stmtList M := by
        rw [hc'eq, ctrlList, List.mem_cons] at hc'
        rcases hc' with h0 | h1
        · cases h0
        · rw [List.mem_dedup, List.mem_flatMap] at h1
          obtain ⟨s', hs', hv'⟩ := h1
          rcases List.mem_map.mp hv' with ⟨_, _, heq⟩
          exact (Prod.mk.inj (Option.some.inj heq)).1 ▸ hs'
      have hap_lt : optSymIdx M k' (some (f v)) < spec.A_num :=
        optSymIdx_lt M (mem_optSymList_some M (mem_symList_push M hs_mem v))
      rcases List.mem_cons.mp h8c with rfl | h8c
      · cases h1 : α (vCtrl spec.Q_num t (ctrlIdx M c'))
        · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
          have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
          have hcfgt : cfg t = ⟨some (.push k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl (hceq.symm.trans hc'eq)
          refine (hα_vs (t + 1) (by omega) k' 0 (by omega) _ hap_lt).mpr ?_
          rw [hcfg_succ, hcfgt]
          simp only [microStep, Function.update_self, List.getElem?_cons_zero]
      · rcases List.mem_flatMap.mp h8c with ⟨p, hp, h8c⟩
        rcases List.mem_map.mp h8c with ⟨a, ha, rfl⟩
        have hplt : p < S := List.mem_range.mp hp
        have halt : a < spec.A_num := List.mem_range.mp ha
        cases h1 : α (vCtrl spec.Q_num t (ctrlIdx M c'))
        · exact ⟨_, List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h1⟩
        · cases h2 : α (vs t (kIdx M k') p a)
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp only [LitSat, ↓reduceIte]; exact congrArg (!·) h2⟩
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
            simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
            have hceq := ctrlIdx_inj M hc' (microRun_closed M inp t).1 ((hα_vc t (by omega) _ (ctrlIdx_lt M hc')).mp h1)
            have haeq := (hα_vs t (by omega) k' p (by omega) a halt).mp h2
            have hcfgt : cfg t = ⟨some (.push k' f q', v), (cfg t).stk⟩ := MicroCfg.eq_of_ctrl (hceq.symm.trans hc'eq)
            refine (hα_vs (t + 1) (by omega) k' (p + 1) (by omega) a halt).mpr ?_
            rw [hcfg_succ, hcfgt]
            simp only [microStep, Function.update_self, List.getElem?_cons_succ]
            exact haeq
    · -- 9. clAcc
      simp only [List.mem_singleton] at h9; subst h9
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simp only [LitSat, Bool.false_eq_true, ↓reduceIte]
      refine (hα_vs T_micro (by omega) M.tm.k₁ 0 (by omega) spec.a_out_true ha_out).mpr ?_
      dsimp only [cfg, inp]
      rw [hRunOut cert hc_len, hVtrue]
      simp [haltList, spec, tmToSpec]

end ConcreteSpec

end OMA.CqaPKH3.CookLevin


/-! ## Final Theorem: `OMA.solution` -/

theorem OMA.solution : OMA.R_cqa_primary_key_dichotomy_R1.H3 := by
  intro n ar key hkey q hwt hnodup ⟨D, hDwt, hDcert, L, hLempty, hLstep⟩ K hKcoNP
  have hwtQ : ∀ A ∈ q.toFinset, A.2.length = ar A.1 := fun A hA => hwt A (List.mem_toFinset.mp hA)
  have hsjf : ∀ A ∈ q.toFinset, ∀ B ∈ q.toFinset, A.1 = B.1 → A = B := by
    intro A hA B hB heq
    rw [List.mem_toFinset] at hA hB
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
    have hidx : i = j := OMA.CqaPKH3.AttackGraph.nodup_getElem_inj hnodup
      (by simpa using hi) (by simpa using hj) (by simpa using heq)
    subst hidx; rfl
  -- Step 1: By Theorem 1 (`no_strong_cycle_counter_repair`), `q` MUST have a strong cycle!
  have hSC : OMA.CqaPKH3.AttackGraph.HasStrongCycle key q.toFinset ∅ := by
    by_contra hno
    have hcertF : OMA.CqaPKH3.AttackGraph.CertainFixed key q.toFinset ∅ (fun _ => 0) D := by
      intro r hr
      obtain ⟨μ, hμ⟩ := hDcert r hr
      exact ⟨μ, fun _ hx => absurd hx (Finset.notMem_empty _), fun A hA => hμ A (List.mem_toFinset.mp hA)⟩
    have hwin : OMA.CqaPKH3.AttackGraph.WinStrat key q.toFinset ∅ (fun _ => 0) D L := by
      refine ⟨hLempty, fun S hLS hSD hScard => ?_⟩
      have hScard' : S.card ≤ q.length := hScard.trans (List.toFinset_card_le q)
      obtain ⟨hns, hresp⟩ := hLstep S hLS hSD hScard'
      refine ⟨fun ⟨μ, _, hμ⟩ => hns ⟨μ, fun A hA => hμ A (List.mem_toFinset.mpr hA)⟩, ?_⟩
      intro u hu
      obtain ⟨v, hvD, hke, hvL⟩ := hresp u hu
      exact ⟨v, hvD, hke, fun T hT hTcard => hvL T hT (hTcard.trans (List.toFinset_card_le q))⟩
    exact OMA.CqaPKH3.AttackGraph.no_strong_cycle_counter_repair hkey
      q.toFinset.card q.toFinset le_rfl hwtQ hsjf ∅ (fun _ => 0) D hDwt hno ⟨L, hwin⟩ hcertF
  -- Step 2: By Theorem 2 (`strong_cycle_gives_strong_pair`), extract a strong pair `(F, G)`!
  obtain ⟨F, G, hSP⟩ := OMA.CqaPKH3.AttackGraph.strong_cycle_gives_strong_pair hkey hwtQ hSC
  -- Step 3: Unpack `K ∈ InCoNP` (`Kᶜ ∈ InNP`), compile `M` → `CNF` → `MonoCNF` → `RawFact` DB → `List Bool`!
  rcases hKcoNP with ⟨p_cert, V, ⟨M⟩, hV⟩
  let VG := OMA.CqaPKH3.AttackGraph.fdClosure key q.toFinset ∅ (OMA.CqaPKH3.AttackGraph.keyVars key G)
  let UG := OMA.CqaPKH3.AttackGraph.fdClosure key (q.toFinset.erase G) ∅ (OMA.CqaPKH3.AttackGraph.keyVars key G)
  let UF := OMA.CqaPKH3.AttackGraph.fdClosure key (q.toFinset.erase F) ∅ (OMA.CqaPKH3.AttackGraph.keyVars key F)
  let spec := OMA.CqaPKH3.CookLevin.tmToSpec M p_cert
  let f : List Bool → List Bool := fun w =>
    OMA.CqaPKH3.MonoReduction.encRawFactList
      (OMA.CqaPKH3.MonoReduction.buildRawDB q G VG UG UF
        (OMA.CqaPKH3.CookLevin.cnfToMono
          (OMA.CqaPKH3.CookLevin.compileSpec spec w)))
  have hf_pt : OMA.CqaPKH3.PT.ComplexityTheory.IsPolyTime f :=
    OMA.CqaPKH3.MonoReduction.compP
      (OMA.CqaPKH3.MonoReduction.compP
        (OMA.CqaPKH3.MonoReduction.compP
          (OMA.CqaPKH3.CookLevin.isPolyTime_compileSpec spec)
          OMA.CqaPKH3.CookLevin.isPolyTime_cnfToMono)
        (OMA.CqaPKH3.MonoReduction.isPolyTime_buildRawDB q G VG UG UF))
      OMA.CqaPKH3.MonoReduction.isPolyTime_encRawFactList
  refine ⟨f, OMA.CqaPKH3.PolyBridge.tm2List_of_isPolyTime hf_pt, fun w => ?_⟩
  let ψ := OMA.CqaPKH3.CookLevin.compileSpec spec w
  let φ := OMA.CqaPKH3.CookLevin.cnfToMono ψ
  let db := OMA.CqaPKH3.MonoReduction.buildDB q G VG UG UF φ
  have hwf_cnf : OMA.CqaPKH3.CookLevin.WellFormedCNF ψ :=
    OMA.CqaPKH3.CookLevin.tmToSpec_wellFormed M p_cert w
  have hwf_mono : OMA.CqaPKH3.MonoReduction.WellFormedMono φ :=
    OMA.CqaPKH3.CookLevin.cnfToMono_wellFormed hwf_cnf
  have hfw_eq : f w = OMA.S_cqa_primary_key_dichotomy.encFactList db := by
    rw [OMA.CqaPKH3.MonoReduction.encFactList_eq_encRawFactList,
      OMA.CqaPKH3.MonoReduction.buildRawDB_eq]
  have hdb_wt : ∀ u ∈ db, u.2.length = ar u.1 :=
    OMA.CqaPKH3.MonoReduction.buildDB_wellTyped hwt (List.mem_toFinset.mp hSP.2.1) VG UG UF φ
  have hiff1 : w ∈ K ↔ ¬ OMA.CqaPKH3.CookLevin.CNFSat ψ := by
    rw [OMA.CqaPKH3.CookLevin.tmToSpec_sat_iff M p_cert w]
    have hcomp := hV w
    simp only [Set.mem_compl_iff] at hcomp
    by_cases hw : w ∈ K
    · simp only [hw, true_iff]
      exact fun h => (hcomp.mpr h) hw
    · simp only [hw, false_iff, not_not]
      exact hcomp.mp hw
  have hiff2 : ¬ OMA.CqaPKH3.CookLevin.CNFSat ψ ↔ ¬ OMA.CqaPKH3.MonoReduction.MonoSat φ := by
    rw [OMA.CqaPKH3.CookLevin.cnfToMono_sat_iff hwf_cnf]
  have hiff3 : ¬ OMA.CqaPKH3.MonoReduction.MonoSat φ ↔
      OMA.S_cqa_primary_key_dichotomy.Certain key q db.toFinset :=
    OMA.CqaPKH3.MonoReduction.buildDB_certain_iff hkey hwt hnodup hSP hwf_mono
  rw [hiff1, hiff2, hiff3]
  constructor
  · intro hcert
    exact ⟨db, hdb_wt, hfw_eq.symm, hcert⟩
  · rintro ⟨l, _, hl_enc, hl_cert⟩
    have hl_eq : l = db := OMA.CqaPKH3.MonoReduction.encFactList_injective (hl_enc.trans hfw_eq)
    rwa [← hl_eq]
