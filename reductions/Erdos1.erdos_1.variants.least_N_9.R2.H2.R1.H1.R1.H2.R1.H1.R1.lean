import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1

/-! Split the maximum-153 case where every other element is at most 149 by the second-largest
element: 148..149, 146..147, 144..145, or at most 143. Each case is a smaller rejection search. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Finset

/-- The second-largest element lies in [148, 149]. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∃ x ∈ A, 148 ≤ x ∧ x ≤ 149) →
    (∀ x ∈ A, 149 < x → x = 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element lies in [146, 147]. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∃ x ∈ A, 146 ≤ x ∧ x ≤ 147) →
    (∀ x ∈ A, 147 < x → x = 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- The second-largest element lies in [144, 145]. -/
def H3 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∃ x ∈ A, 144 ≤ x ∧ x ≤ 145) →
    (∀ x ∈ A, 145 < x → x = 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

/-- Every element other than 153 is at most 143. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 153 → 153 ∈ A → (∀ x ∈ A, 143 < x → x = 153) → A.card = 9 →
    87381 ≤ (∑ x ∈ A, x ^ 2) → 511 ≤ A.sum id → 2 ≤ (A.filter (96 ≤ ·)).card →
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 A hA hM hrest hc hsq hsum htwo
  have hle : ∀ x ∈ A, x = 153 ∨ x ≤ 149 := fun x hx => by
    by_cases h : x = 153
    · exact Or.inl h
    · exact Or.inr (hrest x (mem_erase.mpr ⟨h, hx⟩))
  by_cases c1 : ∃ x ∈ A, 148 ≤ x ∧ x ≤ 149
  · exact h1 A hA hM c1 (fun x hx h => by have := hle x hx; omega) hc hsq hsum htwo
  have n1 : ∀ x ∈ A, ¬ (148 ≤ x ∧ x ≤ 149) := fun x hx h => c1 ⟨x, hx, h⟩
  by_cases c2 : ∃ x ∈ A, 146 ≤ x ∧ x ≤ 147
  · exact h2 A hA hM c2 (fun x hx h => by have := hle x hx; have := n1 x hx; omega)
      hc hsq hsum htwo
  have n2 : ∀ x ∈ A, ¬ (146 ≤ x ∧ x ≤ 147) := fun x hx h => c2 ⟨x, hx, h⟩
  by_cases c3 : ∃ x ∈ A, 144 ≤ x ∧ x ≤ 145
  · exact h3 A hA hM c3
      (fun x hx h => by have := hle x hx; have := n1 x hx; have := n2 x hx; omega)
      hc hsq hsum htwo
  have n3 : ∀ x ∈ A, ¬ (144 ≤ x ∧ x ≤ 145) := fun x hx h => c3 ⟨x, hx, h⟩
  exact h4 A hA hM
    (fun x hx h => by
      have := hle x hx; have := n1 x hx; have := n2 x hx; have := n3 x hx; omega)
    hc hsq hsum htwo

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H1_R1_H2_R1_H1_R1
