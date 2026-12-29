import Restrict
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

omit [NeZero d]
def partner (s : ι → ℝ) (U : Matrix α ι ℂ) (V : Matrix β ι ℂ) (p : α × β) :=
  ∑ a, (s a:ℂ) * star (U p.1 a) * star (V p.2 a)

lemma factor_sum (L : α → β → ℂ) (R : ι → ι → ℂ) :
    ∑ i, ∑ j, ∑ a, ∑ b, L i j * R a b =
    (∑ i, ∑ j, L i j) * (∑ a, ∑ b, R a b) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul]

lemma split_sum {κ : Type} [Fintype κ] (f : α → β → ι → κ → ℂ) :
    ∑ a, ∑ b, ∑ i, ∑ j, f a b i j = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

lemma transfer (s : ι → ℝ) (U : Matrix α ι ℂ) (V : Matrix β ι ℂ)
    (A : Ch α d) (B : Ch β d) :
    enc (partner s U V) A B = form s (pull U A) (pull V B) := by
  ext i j
  let g (p : α × β) (a : ι) := (s a:ℂ) * star (U p.1 a) * star (V p.2 a)
  have he (p q : α × β) :
      partner s U V p * star (partner s U V q) * A (p.1,i.1) (q.1,j.1) * B (p.2,i.2) (q.2,j.2) =
      ∑ a, ∑ b, g p a * star (g q b) * A (p.1,i.1) (q.1,j.1) * B (p.2,i.2) (q.2,j.2) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, partner,g,star_sum]
  simp only [enc,he,form,pull_entry]
  rw [swap4]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [split_sum]
  conv_rhs =>
    rw [mul_assoc ((s a:ℂ)*s b),← factor_sum]
    simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [g,star_mul,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

end SC
