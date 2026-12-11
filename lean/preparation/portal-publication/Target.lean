import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (prime : d.Prime), Odd d →
    letI : NeZero d := ⟨prime.ne_zero⟩
    ∀ (m n : ℕ), 0 < m → 0 < n →
      let Input := ZMod d × ZMod d
      let Setting := Option (ZMod d)
      let MessagePair := Fin d × Fin d
      let Choi := fun k : ℕ =>
        Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ
      let isChannel := fun (k : ℕ) (J : Choi k) =>
        J.PosSemidef ∧
          ∀ a b : Fin k,
            Finset.univ.sum (fun i : Fin d => J (a, i) (b, i)) =
              (if a = b then 1 else 0)
      ∀ ψ : Fin m × Fin n → ℂ,
        Finset.univ.sum (fun ab : Fin m × Fin n => Complex.normSq (ψ ab)) = 1 →
        let encodedState (A : Choi m) (B : Choi n) : Matrix MessagePair MessagePair ℂ :=
          fun i j =>
            Finset.univ.sum (fun ab : Fin m × Fin n =>
              Finset.univ.sum (fun uv : Fin m × Fin n =>
                ψ ab * star (ψ uv) *
                  A (ab.1, i.1) (uv.1, j.1) * B (ab.2, i.2) (uv.2, j.2)))
        let overlap := fun (A : Choi m) (B : Choi n) =>
          (Finset.univ.sum (fun i : Fin d =>
            Finset.univ.sum (fun j : Fin d => encodedState A B (i, i) (j, j)))).re /
              (d : ℝ)
        let win := fun (z : Setting) (x y : Input) =>
          match z with
          | none => x.1 - y.1
          | some t => x.2 + y.2 - 2 * t * (x.1 - y.1)
        let score := fun (A : Input → Choi m) (B : Input → Choi n)
            (M : Setting → ZMod d → Matrix MessagePair MessagePair ℂ) =>
          (Finset.univ.sum (fun x : Input =>
            Finset.univ.sum (fun y : Input =>
              Finset.univ.sum (fun z : Setting =>
                (Matrix.trace (encodedState (A x) (B y) * M z (win z x y))).re)))) /
            ((d : ℝ) ^ 4 * ((d : ℝ) + 1))
        ∃ fraction : ℝ,
          IsGreatest
            {s : ℝ | ∃ (A : Choi m) (B : Choi n),
              isChannel m A ∧ isChannel n B ∧ overlap A B = s}
            fraction ∧
          IsGreatest
            {r : ℝ | ∃ (A : Input → Choi m) (B : Input → Choi n)
                (M : Setting → ZMod d → Matrix MessagePair MessagePair ℂ),
              (∀ x, isChannel m (A x)) ∧
              (∀ y, isChannel n (B y)) ∧
              (∀ z c, (M z c).PosSemidef) ∧
              (∀ z, Finset.univ.sum (fun c : ZMod d => M z c) = 1) ∧
              score A B M = r}
            ((1 + (d : ℝ) * fraction) / ((d : ℝ) + 1))
