import Common
import Compact
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open scoped Kronecker
omit [NeZero d]

def wire (d : ℕ) (U : Matrix α ι ℂ) := U ⊗ₖ (1 : Mat (Fin d))
def pull (U : Matrix α ι ℂ) (A : Ch α d) : Ch ι d :=
  (wire d U)ᴴ * A * wire d U

omit [Fintype ι] in
lemma pull_entry (U : Matrix α ι ℂ) (A : Ch α d) (a b : ι) (i j : Fin d) :
    pull U A (a,i) (b,j) =
      ∑ r, ∑ t, star (U r a) * A (r,i) (t,j) * U t b := by
  simp only [pull,wire,mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.one_apply,star_mul]
  simp [mul_ite,ite_mul,Finset.sum_mul]
  rw [Finset.sum_comm]

variable [DecidableEq α] [DecidableEq ι]

omit [Fintype ι] [DecidableEq α] in
lemma wire_iso {U : Matrix α ι ℂ} (hu : Uᴴ * U = 1) :
    (wire d U)ᴴ * wire d U = 1 := by
  simp only [wire,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu,
    Matrix.one_mul,one_kronecker_one]

omit [DecidableEq ι] [Fintype ι] in
lemma partial_pull (U : Matrix α ι ℂ) {A : Ch α d} (ha : channel A) (i j : ι) :
    ∑ k, pull U A (i,k) (j,k) = (Uᴴ * U) i j := by
  simp only [pull_entry]
  rw [Finset.sum_comm,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.mul_sum,ha.2,conjTranspose_apply]
  simp [mul_ite,ite_mul]

lemma pull_channel {U : Matrix α ι ℂ} (hu : Uᴴ * U = 1)
    {A : Ch α d} (ha : channel A) : channel (pull U A) := by
  exact ⟨ha.1.conjTranspose_mul_mul_same _,fun i j => by rw [partial_pull U ha,hu,Matrix.one_apply]⟩

variable [NeZero d]
lemma extend {U : Matrix α ι ℂ} (hu : Uᴴ * U = 1)
    {A : Ch ι d} (ha : channel A) : ∃ B : Ch α d, channel B ∧ pull U B = A := by
  let W := wire d U
  have hw : Wᴴ * W = 1 := wire_iso hu
  let F : Ch α d := 1 - W * Wᴴ
  have hf : F.PosSemidef := by
    have he : Fᴴ * F = F := by
      unfold F
      rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,
        sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,hw,Matrix.one_mul,
        sub_self,sub_zero]
    rw [← he]
    exact posSemidef_conjTranspose_mul_self _
  let B := pull Uᴴ A + (d:ℂ)⁻¹ • F
  have hv : wire d Uᴴ = Wᴴ := by simp [W,wire,conjTranspose_kronecker]
  refine ⟨B,⟨(ha.1.conjTranspose_mul_mul_same _).add (hf.smul
    (by positivity : (0:ℂ) ≤ (d:ℂ)⁻¹)),?_⟩,?_⟩
  · intro i j
    have hent (k : Fin d) : F (i,k) (j,k) = (1 - U * Uᴴ : Mat α) i j := by
      simp only [F,W,wire,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
        Matrix.sub_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq,eq_self,and_true,
        ite_true,mul_one]
    simp only [B,Matrix.add_apply,Finset.sum_add_distrib,partial_pull Uᴴ ha,
      conjTranspose_conjTranspose,Matrix.smul_apply,smul_eq_mul,hent, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne d),one_mul,Matrix.sub_apply,
      Matrix.one_apply, add_sub_cancel]
  · have he : F * W = 0 := by unfold F; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hw, Matrix.mul_one,sub_self]
    change Wᴴ * B * W = A
    unfold B pull
    rw [hv,conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,he,
      smul_zero,add_zero,Matrix.mul_assoc,hw,Matrix.mul_one,← Matrix.mul_assoc,hw,one_mul]

end SC
