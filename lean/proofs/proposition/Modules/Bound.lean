import Norm
import Lines
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open scoped Kronecker

omit [NeZero d] in
lemma sq_pair (A B : Mat (Fin d)) : sq (A ⊗ₖ B) = sq A * sq B := by
  simp only [sq, Fintype.sum_prod_type,kronecker_apply,norm_mul,mul_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum]

omit [NeZero d] in
lemma trace_bound (A B : Mat (Fin d)) (C : Mat (P d)) (hc : sq C ≤ (d:ℝ)^2) :
    ((A ⊗ₖ B)*C).trace.re ≤ d / 2 * (sq A + sq B) := by
  have h := trCS (A ⊗ₖ B) C
  rw [sq_pair] at h
  have hp (D : Mat (Fin d)) : 0 ≤ sq D := by unfold sq; positivity
  have he := h.trans (mul_le_mul_of_nonneg_left hc (mul_nonneg (hp A) (hp B)))
  have he' : (sq A * sq B) * (d:ℝ)^2 ≤ (d / 2 * (sq A + sq B))^2 := by
    nlinarith [sq_nonneg ((d:ℝ) * (sq A - sq B))]
  exact le_of_sq_le_sq (he.trans he') (mul_nonneg (by positivity) (add_nonneg (hp A) (hp B)))

omit [NeZero d] in
lemma tr_form (s : ι → ℝ) (A B : Ch ι d) (C : Mat (P d)) :
    (form s A B * C).trace.re =
    ∑ a, ∑ b, s a * s b * ((innerBlock A a b ⊗ₖ innerBlock B a b)*C).trace.re := by
  simp only [trace,diag_apply,mul_apply,form,Finset.sum_mul,Complex.re_sum]
  rw [swap4]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i,r⟩ := i
  obtain ⟨j,t⟩ := j
  simp only [kronecker_apply,innerBlock]
  rw [← re_weight]
  congr 1
  ring

omit [NeZero d] in
lemma state_bound {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (A B : Ch ι d)
    (C : Mat (P d)) (hc : sq C ≤ (d:ℝ)^2) :
    (form s A B * C).trace.re ≤ d/2 * (mass s A + mass s B) := by
  rw [tr_form]
  simp only [mass,← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (trace_bound (innerBlock A a b) (innerBlock B a b) C hc) (mul_nonneg (hs a) (hs b)))
  simp only [sq,innerBlock]
  exact le_of_eq (by ring)

end SC
