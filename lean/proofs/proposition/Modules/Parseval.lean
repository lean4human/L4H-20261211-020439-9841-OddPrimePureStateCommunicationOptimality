import Lines
import Common
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar
abbrev K (d : ℕ) := {k : ZMod d // k ≠ 0}
abbrev Mode (d : ℕ) := Z d × K d
def phase (e : X d ≃ X d) (u : Mode d) (x : X d) := χ (line u.1 (e x) * u.2.val)

lemma split_zero (f : ZMod d → ℂ) :
    ∑ k, f k = f 0 + ∑ k : K d, f k.val := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun k : ZMod d => k ≠ 0) f
  rw [← h, add_comm]
  congr 1
  let z : {k : ZMod d // ¬ k ≠ 0} := ⟨0,not_not.mpr rfl⟩
  have eu (k : {k : ZMod d // ¬ k ≠ 0}) : k = z := Subtype.ext (not_not.mp k.property)
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun k _ hne => False.elim (hne (eu k)))]

lemma chi_nonzero (a : ZMod d) :
    ∑ k : K d, χ (a*k.val) = (if a = 0 then (d:ℂ) else 0) - 1 := by
  have h := chi_sum a
  rw [split_zero,mul_zero,map_zero_eq_one] at h
  exact eq_sub_of_add_eq (by rwa [add_comm])

lemma ortho [Fact (Nat.Prime d)] (odd : Odd d) (e : X d ≃ X d) (x y : X d) :
    ∑ u, phase e u x * star (phase e u y) =
      (if x = y then (d:ℂ)^2 else 0) - 1 := by
  simp only [phase,Fintype.sum_prod_type, Complex.star_def, ← map_neg_eq_conj,
    ← map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, chi_nonzero, sub_eq_zero]
  have hc (z : Z d) : (if line z (e x) = line z (e y) then (d:ℂ) else 0) =
      d * (if line z (e x) = line z (e y) then (1:ℂ) else 0) := by simp [mul_ite]
  simp only [hc,Finset.sum_sub_distrib, ← Finset.mul_sum,line_count odd, e.injective.eq_iff,
    Finset.sum_const,Finset.card_univ,Fintype.card_option,ZMod.card,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  split <;> ring

lemma expand_sq (f : ι → ℂ) :
    (↑(‖∑ i, f i‖^2) : ℂ) = ∑ i, ∑ j, f i * star (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma parseval [Fact (Nat.Prime d)] (odd : Odd d) (e : X d ≃ X d) (f : X d → ℂ) :
    ∑ u, ‖∑ x, phase e u x * f x‖ ^ 2 =
      (d:ℝ)^2 * (∑ x, ‖f x‖^2) - ‖∑ x, f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_pow (d : ℝ),Complex.ofReal_natCast,expand_sq]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  have he (y : X d) :
      ∑ u, phase e u x * f x * star (phase e u y * f y) =
      (if x = y then (d:ℂ)^2 * (f y * star (f y)) else 0) - f x * star (f y) := by
    calc
      _ = (∑ u, phase e u x * star (phase e u y)) * (f x * star (f y)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [star_mul]; ring
      _ = _ := by
        rw [ortho odd]
        split
        · subst y; ring
        · ring
  simp only [he,Finset.sum_sub_distrib,Fintype.sum_ite_eq]
  simp only [Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

end SC
