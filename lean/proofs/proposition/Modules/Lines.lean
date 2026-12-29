import Base
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

open AddChar
abbrev χ {d : ℕ} [NeZero d] := (ZMod.stdAddChar : AddChar (ZMod d) ℂ)
def line (z : Z d) (x : X d) : ZMod d :=
  match z with
  | none => x.1
  | some t => x.2 - 2*t*x.1

def flip (d : ℕ) : X d ≃ X d where
  toFun y := (-y.1, y.2)
  invFun y := (-y.1, y.2)
  left_inv y := by simp
  right_inv y := by simp

omit [NeZero d] in
lemma win_line (z : Z d) (x y : X d) : win z x y = line z x + line z (flip d y) := by
  cases z <;> simp only [win,line,flip,Equiv.coe_fn_mk] <;> ring

omit [NeZero d] in
lemma line_add (z : Z d) (x y : X d) : line z (x+y) = line z x + line z y := by
  cases z <;> simp only [line,Prod.fst_add,Prod.snd_add]
  ring

lemma chi_sum (a : ZMod d) :
    ∑ k, χ (a*k) = if a = 0 then (d:ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha,map_zero_eq_one,ZMod.card]
  · rw [ite_eq_right ha]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d ha)

lemma line_count [Fact (Nat.Prime d)] (odd : Odd d) (x y : X d) :
    ∑ z, (if line z x = line z y then (1:ℂ) else 0) =
      1 + if x = y then (d:ℂ) else 0 := by
  rw [Fintype.sum_option]
  simp only [line]
  by_cases hx : x.1 = y.1
  · by_cases hy : x.2 = y.2
    · have he := Prod.ext hx hy
      simp [he,ZMod.card]
    · have hn : x ≠ y := fun e => hy (congrArg Prod.snd e)
      simp [hx,hy,hn]
  · have hn : x ≠ y := fun e => hx (congrArg Prod.fst e)
    have ht : (2:ZMod d) ≠ 0 := by
      have hp : Nat.Prime d := Fact.out
      have hlt : 2 < d := lt_of_le_of_ne hp.two_le (by
        rintro rfl
        exact (by decide : ¬ Odd 2) odd)
      have hn' := (ZMod.natCast_eq_zero_iff 2 d).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) hlt)
      simpa using hn'
    have hc := mul_ne_zero ht (sub_ne_zero.mpr hx)
    have he (t : ZMod d) : x.2 - 2*t*x.1 = y.2 - 2*t*y.1 ↔
        t = (x.2 - y.2) / (2 * (x.1 - y.1)) := by
      rw [eq_div_iff hc]
      constructor <;> intro h <;> linear_combination -h
    simp [he,hx,hn]

end SC
