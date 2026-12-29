import Target
noncomputable section
namespace SC
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {d : ℕ} [NeZero d] {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

abbrev X (d : ℕ) := ZMod d × ZMod d
abbrev Z (d : ℕ) := Option (ZMod d)
abbrev P (d : ℕ) := Fin d × Fin d
abbrev Mat (α : Type) := Matrix α α ℂ
abbrev Ch (α : Type) (d : ℕ) := Mat (α × Fin d)
abbrev Meas (d : ℕ) := Z d → ZMod d → Mat (P d)

def channel [DecidableEq α] (A : Ch α d) : Prop :=
  A.PosSemidef ∧ ∀ a b, ∑ i : Fin d, A (a,i) (b,i) = if a = b then 1 else 0

def valid (M : Meas d) : Prop :=
  (∀ z c, (M z c).PosSemidef) ∧ (∀ z, ∑ c, M z c = 1)

def win (z : Z d) (x y : X d) :=
  match z with
  | none => x.1 - y.1
  | some t => x.2 + y.2 - 2 * t * (x.1 - y.1)

def enc (ψ : α × β → ℂ) (A : Ch α d) (B : Ch β d) : Mat (P d) := fun i j =>
  ∑ ab, ∑ uv, ψ ab * star (ψ uv) * A (ab.1,i.1) (uv.1,j.1) * B (ab.2,i.2) (uv.2,j.2)

def ov (D : Mat (P d)) : ℝ := (∑ i : Fin d, ∑ j : Fin d, D (i,i) (j,j)).re / d

def game (D : X d → X d → Mat (P d)) (M : Meas d) : ℝ :=
  (∑ x, ∑ y, ∑ z, (D x y * M z (win z x y)).trace.re) / ((d : ℝ)^4 * (d+1))

def form (s : ι → ℝ) (A B : Ch ι d) : Mat (P d) := fun i j =>
  ∑ a, ∑ b, (s a : ℂ) * s b * A (a,i.1) (b,j.1) * B (a,i.2) (b,j.2)

def mass (s : ι → ℝ) (A : Ch ι d) : ℝ :=
  ∑ a, ∑ b, s a * s b * (∑ i : Fin d, ∑ j : Fin d, ‖A (a,i) (b,j)‖^2)

def innerBlock (A : Ch ι d) (a b : ι) : Mat (Fin d) :=
  fun i j => A (a,i) (b,j)

def sq {κ : Type} [Fintype κ] (M : Mat κ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖^2

variable [DecidableEq ι] [DecidableEq α] [DecidableEq β]

def goal (ψ : α × β → ℂ) (d : ℕ) [NeZero d] :=
  ∃ f : ℝ,
    IsGreatest {r : ℝ | ∃ (A : Ch α d) (B : Ch β d), channel A ∧ channel B ∧
      ov (enc ψ A B) = r} f ∧
    IsGreatest {r : ℝ | ∃ (A : X d → Ch α d) (B : X d → Ch β d) (M : Meas d),
       (∀ x, channel (A x)) ∧ (∀ y, channel (B y)) ∧ valid M ∧
       game (fun x y => enc ψ (A x) (B y)) M = r}
       ((1 + d * f) / ((d : ℝ) + 1))

end SC
