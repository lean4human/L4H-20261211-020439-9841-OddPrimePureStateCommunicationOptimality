import Bell
import Common
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar
def shiftD (x : X d) : Fin d ≃ Fin d :=
  ((ZMod.finEquiv d).toEquiv.trans (Equiv.addRight x.1)).trans (ZMod.finEquiv d).toEquiv.symm

lemma val_shift (x : X d) (i : Fin d) : valD (shiftD x i) = valD i + x.1 := by
  simp [valD,shiftD]

def move (x y : X d) := Equiv.prodCongr (shiftD x) (shiftD y)
lemma fst_move (x y : X d) (i : P d) : (move x y i).1 = shiftD x i.1 := rfl
lemma snd_move (x y : X d) (i : P d) : (move x y i).2 = shiftD y i.2 := rfl
def label (x y : X d) := x + flip d y

def twist (x : X d) (A : Ch ι d) : Ch ι d := fun i j =>
  χ ((valD i.2 - valD j.2) * x.2) *
    A (i.1,(shiftD x).symm i.2) (j.1,(shiftD x).symm j.2)

lemma twist_channel [DecidableEq ι] {A : Ch ι d} (ha : channel A) (x : X d) :
    channel (twist x A) := by
  constructor
  · let r (i : ι × Fin d) := (i.1,(shiftD x).symm i.2)
    let D := diagonal (fun i : ι × Fin d => χ (valD i.2 * x.2))
    have h := (ha.1.submatrix r).mul_mul_conjTranspose_same D
    suffices he : twist x A = D * A.submatrix r r * Dᴴ by rwa [he]
    ext i j
    simp only [twist,D,diagonal_mul,diagonal_conjTranspose,mul_diagonal,submatrix_apply,r,
      Pi.star_apply,Complex.star_def, ← map_neg_eq_conj]
    rw [sub_mul,sub_eq_add_neg,map_add_eq_mul]
    ring
  · intro a b
    simp only [twist,sub_self,zero_mul,map_zero_eq_one,one_mul]
    exact ((shiftD x).symm.sum_comp fun i => A (a,i) (b,i)).trans (ha.2 a b)

def angle (x y : X d) (i j : P d) :=
  (valD i.1 - valD j.1) * x.2 + (valD i.2 - valD j.2) * y.2

lemma form_move (s : ι → ℝ) (A B : Ch ι d) (x y : X d) (i j : P d) :
    form s (twist x A) (twist y B) (move x y i) (move x y j) =
    χ (angle x y i j) * form s A B i j := by
  simp only [form,fst_move,snd_move,twist,Equiv.symm_apply_apply,val_shift,
    add_sub_add_right_eq_sub,angle,map_add_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma move_dif (x y : X d) (i : P d) :
    dif (move x y i) = dif i + (label x y).1 := by
  simp only [dif,fst_move,snd_move,val_shift,label,flip,Prod.fst_add,Equiv.coe_fn_mk]
  ring

lemma bell_move (x y h : X d) (i j : P d) :
    bell (h + label x y) (move x y i) (move x y j) =
      χ (angle x y i j) * bell h i j := by
  simp only [bell_entry,move_dif,Prod.fst_add,add_left_inj,Prod.snd_add,
    fst_move,val_shift,add_sub_add_right_eq_sub]
  split
  · rename_i he
    have he' : valD i.1 - valD j.1 = valD i.2 - valD j.2 := by
      unfold dif at he
      linear_combination -he.1 + he.2
    have t : (valD i.1 - valD j.1) * (h.2 + (label x y).2) =
        angle x y i j + (valD i.1 - valD j.1) * h.2 := by
      simp only [angle,he',label,flip,Equiv.coe_fn_mk,Prod.snd_add]
      ring
    rw [t,map_add_eq_mul]; ring
  · simp

end SC
