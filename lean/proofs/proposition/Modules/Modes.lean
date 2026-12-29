import Energy
import Norm
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar

def coeff (M : Meas d) (u : Mode d) : Mat (P d) :=
  ∑ c, χ ((-c)*u.2.val) • M u.1 c

lemma coeff_bound {M : Meas d} (hm : valid M) (u : Mode d) :
    sq (coeff M u) ≤ (d:ℝ)^2 := by
  have h := povm_bound (M u.1) (fun c => χ ((-c)*u.2.val))
    (fun _ => AddChar.norm_apply _ _) (hm.1 u.1) (hm.2 u.1)
  simpa only [coeff,P,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using h

lemma mode_expansion (f : ZMod d → ℂ) (w : ZMod d) :
    (d:ℂ) * f w = ∑ c, f c + ∑ k : K d, χ (w*k.val) * ∑ c, χ ((-c)*k.val) * f c := by
  simp only [Finset.mul_sum,← mul_assoc,← map_add_eq_mul,← add_mul, ← sub_eq_add_neg]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_mul,chi_nonzero,sub_eq_zero]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · simp only [ite_true,eq_self];ring
  · intro c _ hc;rw [ite_eq_right (Ne.symm hc)];ring

lemma trace_mode {M : Meas d} (hm : valid M) (D : Mat (P d)) (hd : D.trace = 1)
    (x y : X d) (z : Z d) :
    (d:ℂ) * (D * M z (win z x y)).trace = 1 +
      ∑ k : K d, (phase (Equiv.refl _) (z,k) x * phase (flip d) (z,k) y) *
        (D * coeff M (z,k)).trace := by
  rw [mode_expansion (fun c => (D * M z c).trace) (win z x y)]
  have h : ∑ c, (D * M z c).trace = 1 := by
    rw [← trace_sum,← Matrix.mul_sum,hm.2,mul_one,hd]
  rw [h,win_line]
  simp only [phase,Equiv.refl_apply,coeff,Matrix.mul_sum,Matrix.mul_smul,trace_sum,
    trace_smul,smul_eq_mul, add_mul,map_add_eq_mul]

lemma trace_modes {M : Meas d} (hm : valid M) (D : Mat (P d)) (hd : D.trace = 1)
    (x y : X d) :
    (d:ℝ) * (∑ z, (D * M z (win z x y)).trace.re) = d+1 +
      ∑ u : Mode d, ((phase (Equiv.refl _) u x * phase (flip d) u y) *
        (D * coeff M u).trace).re := by
  have h := congrArg Complex.re (Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun z _ => trace_mode hm D hd x y z))
  simp only [Fintype.sum_prod_type,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_option,ZMod.card,nsmul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,Complex.add_re, Complex.one_re,Finset.mul_sum,Nat.cast_add,
    Nat.cast_one,mul_one] at h ⊢
  exact h

end SC
