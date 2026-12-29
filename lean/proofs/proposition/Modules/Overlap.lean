import Common
import Compact
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

omit [NeZero d]
lemma ov_as_sum (s : ι → ℝ) (A B : Ch ι d) :
    ov (form s A B) = (∑ a, ∑ b, s a * s b * (∑ i : Fin d, ∑ j : Fin d,
      (A (a,i) (b,j) * B (a,i) (b,j)).re)) / d := by
  simp only [ov,form,Complex.re_sum,re_weight]
  rw [swap4]
  simp only [Finset.mul_sum]

lemma ov_bar (s : ι → ℝ) (A : Ch ι d) : ov (form s A (bar A)) = mass s A / d := by
  simp only [ov_as_sum,bar,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,mass]

lemma overlap_le {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a) (A B : Ch ι d) :
    ov (form s A B) ≤ (mass s A + mass s B) / 2 / d := by
  rw [ov_as_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_half _ _) (mul_nonneg (hs a) (hs b))

end SC
