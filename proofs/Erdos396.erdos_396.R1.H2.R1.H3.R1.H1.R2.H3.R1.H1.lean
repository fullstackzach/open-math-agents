import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3.R1.H1`

By Kummer's theorem (`Nat.factorization_choose'`) applied to `m.centralBinom = (m + m).choose m`
with upper bound `b = 2 * m + 1 > Nat.log p (m + m)`, `m.centralBinom.factorization p` counts
all `r ∈ Finset.Ico 1 (2 * m + 1)` with `p ^ r ≤ m % p ^ r + m % p ^ r = 2 * (m % p ^ r)`.
-/

-- Credit: @fullstackzach

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R1.H1 := by
  intro p m hp
  have hlt : m + m < p ^ (2 * m + 1) := by
    calc m + m < 2 * m + 1 := by omega
      _ < 2 ^ (2 * m + 1) := Nat.lt_two_pow_self
      _ ≤ p ^ (2 * m + 1) := Nat.pow_le_pow_left hp.two_le _
  have hlog : Nat.log p (m + m) < 2 * m + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) hlt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  omega
