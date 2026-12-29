import Parseval
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def ft (e : X d ≃ X d) (u : Mode d) (A : X d → Ch ι d) : Ch ι d :=
  fun i j => ∑ x, phase e u x * A x i j

omit [NeZero d] in
lemma sum_mass (s : ι → ℝ) (A : α → Ch ι d) :
    ∑ x, mass s (A x) = ∑ a, ∑ b, s a * s b * (∑ i, ∑ j, ∑ x, ‖A x (a,i) (b,j)‖^2) := by
  unfold mass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma parseval_mass [Fact (Nat.Prime d)] (odd : Odd d) (e : X d ≃ X d)
    (s : ι → ℝ) (A : X d → Ch ι d) :
    ∑ u, mass s (ft e u A) =
      (d:ℝ)^2 * (∑ x, mass s (A x)) - mass s (∑ x, A x) := by
  rw [sum_mass s (fun u => ft e u A),sum_mass s A]
  simp only [ft,parseval odd,mass,Matrix.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.mul_sum]
  ring

lemma diag_energy (A : Mat (Fin d)) (h : (∑ i, A i i) = (d:ℂ)^2) :
    (d:ℝ)^3 ≤ sq A := by
  have h1 : (d:ℝ)^2 ≤ ∑ i, ‖A i i‖ := by
    have hh := norm_sum_le (s := Finset.univ) (f := fun i => A i i)
    simpa only [h,norm_pow,Complex.norm_natCast] using hh
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1:ℝ))
    (fun i => ‖A i i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h2
  have h3 := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
  have hp : (0:ℝ) < d := by exact_mod_cast (NeZero.pos d)
  unfold sq
  refine le_trans (b := ∑ i, ‖A i i‖^2) ?_ (Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => ‖A i j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma zero_energy [DecidableEq ι] {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a)
    (hn : ∑ i, s i ^ 2 = 1) (A : X d → Ch ι d) (ha : ∀ x, channel (A x)) :
    (d:ℝ)^3 ≤ mass s (∑ x, A x) := by
  calc
    _ = ∑ a, s a ^ 2 * (d:ℝ)^3 := by rw [← Finset.sum_mul,hn,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun b =>
        s a * s b * sq (innerBlock (∑ x, A x) a b))
        (fun b _ => mul_nonneg (mul_nonneg (hs a) (hs b)) (by unfold sq; positivity))
        (Finset.mem_univ a))
      rw [pow_two]
      refine mul_le_mul_of_nonneg_left (diag_energy _ ?_) (mul_nonneg (hs a) (hs a))
      simp only [innerBlock,Matrix.sum_apply]
      rw [Finset.sum_comm]
      simp [(ha _).2,X,ZMod.card,pow_two]

lemma energy [Fact (Nat.Prime d)] [DecidableEq ι] (odd : Odd d) (e : X d ≃ X d)
    {s : ι → ℝ} (hs : ∀ a, 0 ≤ s a) (hn : ∑ i, s i ^ 2 = 1)
    (A : X d → Ch ι d) (ha : ∀ x, channel (A x)) {q : ℝ} (hq : ∀ x, mass s (A x) ≤ q) :
    ∑ u, mass s (ft e u A) ≤ (d:ℝ)^4 * q - d^3 := by
  rw [parseval_mass odd]
  refine sub_le_sub ?_ (zero_energy hs hn A ha)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hq x)
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  simp only [X, Finset.sum_const,Finset.card_univ,Fintype.card_prod,ZMod.card,nsmul_eq_mul,
    Nat.cast_mul]
  exact le_of_eq (by ring)

end SC
