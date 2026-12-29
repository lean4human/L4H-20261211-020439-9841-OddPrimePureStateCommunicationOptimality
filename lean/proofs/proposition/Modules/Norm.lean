import Common
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open scoped Matrix.Norms.L2Operator

lemma trace_pos [DecidableEq ι] {A B : Mat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨L,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (nonneg_iff_posSemidef.mpr hA)
  rw [star_eq_conjTranspose,Matrix.mul_assoc,trace_mul_comm]
  exact (hB.mul_mul_conjTranspose_same L).trace_nonneg

lemma sq_trace (A : Mat ι) : sq A = (Aᴴ * A).trace.re := by
  simp only [sq,trace,diag_apply,mul_apply,conjTranspose_apply,Complex.re_sum,
    Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [Finset.sum_comm]

lemma weighted_le {w x : ℂ} (h : ‖w‖ = 1) (hx : 0 ≤ x) : (w * x).re ≤ x.re := by
  have he := Complex.re_le_norm (w*x)
  rw [norm_mul,h,one_mul] at he
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hx
  have heq : (x.re : ℂ) = x := Complex.ext rfl hi
  exact he.trans (le_of_eq (by rw [← heq, Complex.norm_of_nonneg hr,Complex.ofReal_re]))

lemma povm_bound [DecidableEq ι] (T : α → Mat ι) (p : α → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (ht : ∀ i, (T i).PosSemidef) (hs : ∑ i, T i = 1) :
    sq (∑ i, p i • T i) ≤ (Fintype.card ι : ℝ) := by
  have hc : ((∑ i, T i) * (∑ j, T j)).trace.re = (Fintype.card ι : ℝ) := by simp [hs]
  rw [sq_trace, ← hc]
  simp only [conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [(ht j).isHermitian.eq,← mul_assoc]
  exact weighted_le (by simp [hp]) (trace_pos (ht j) (ht i))

lemma trCS (A B : Mat ι) :
    ((A*B).trace.re)^2 ≤ sq A * sq B := by
  let f (p : ι × ι) := ‖A p.1 p.2‖
  let g (p : ι × ι) := ‖B p.2 p.1‖
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have ha : ∑ p, f p ^ 2 = sq A := by simp [sq,f,Fintype.sum_prod_type]
  have hb : ∑ p, g p ^ 2 = sq B := by
    simp only [g,sq,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [ha,hb] at h
  refine le_trans ?_ h
  have he : |(A*B).trace.re| ≤ ∑ p, f p * g p := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [trace,diag_apply,mul_apply,f,g,Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (f := fun j => A i j * B j i)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

end SC
