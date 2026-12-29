import Base
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

omit [NeZero d]
lemma swap4 {G : Type} [AddCommMonoid G] {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] (f : A → B → C → D → G) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ab : A × B => fun ce : C × D => f ab.1 ab.2 ce.1 ce.2)
  simpa only [Fintype.sum_prod_type] using h

lemma mul_half (a b : ℂ) : (a*b).re ≤ (‖a‖^2 + ‖b‖^2)/2 := by
  have he := Complex.re_le_norm (a * b)
  rw [norm_mul] at he
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma re_weight (s t : ℝ) (a b : ℂ) :
    ((s:ℂ) * t * a * b).re = s * t * (a*b).re := by
  rw [mul_assoc ((s:ℂ)*t), ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]

lemma form_trace [DecidableEq ι] {s : ι → ℝ} (hs : ∑ i, s i ^ 2 = 1)
    {A B : Ch ι d} (ha : channel A) (hb : channel B) : (form s A B).trace = 1 := by
  simp only [trace,diag_apply,Fintype.sum_prod_type,form]
  rw [swap4]
  simp only [← Finset.mul_sum, hb.2, ← Finset.sum_mul, ← Finset.mul_sum, ha.2]
  have h : (∑ a, (s a:ℂ)^2) = 1 := by exact_mod_cast hs
  simp [mul_ite,← pow_two]
  exact h

end SC
