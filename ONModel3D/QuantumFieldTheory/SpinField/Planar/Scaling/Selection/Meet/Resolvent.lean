module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Solver

/-! Solving every formal degree at once in a single logarithmic
window. The center is fixed exactly and the same inverse works for
every interior row of the actual comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent

open Green Real Filter Finset

open Asymptotics
open scoped Topology

variable {ι H G X E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {ρ K D : ℝ} {l : Filter ι}
    {a δ : ι → ℝ} {n : ι → ℕ} {U V : ι → ℤ → H →L[ℝ] G}
    {W : ι → X × Sequence G →L[ℝ] Sequence H}
    {q : ι → FormalMultilinearSeries ℝ (Sequence H) (Sequence G)}

/-- Additional one-step identities for solving the original linear
equation, beyond the interior estimate. -/
structure SplitRight (B : Trichotomy E F L R P ρ K) : Prop where
  pin : ∀ x, P (B.anchor x) = x
  fixed : ∀ x, R (B.anchor x) = L (B.anchor x)
  forward : ∀ x, R (B.inject (B.forward x)) = L (B.inject x)
  backward : ∀ x, L (B.reverse (B.backward x)) = R (B.reverse x)
  jump : ∀ y, R (B.inject (B.past y)) + L (B.reverse (B.future y)) + R (B.neutral y) = y

theorem SplitRight.modes {B : Trichotomy E F L R P ρ K} (h : SplitRight B) :
    Right B.mode where
  anchor := h.pin
  fixed := h.fixed
  jump := h.jump
  forward k y := by
    have he (j : ℕ) (x : E) :
        R (evolve B.inject B.forward (j+1) x) = L (evolve B.inject B.forward j x) := by
      induction j generalizing x with
      | zero => exact h.forward x
      | succ j ih => exact ih (B.forward x)
    exact he k (B.past y)
  backward k y := by
    have he (j : ℕ) (x : F) :
        L (evolve B.reverse B.backward (j+1) x) = R (evolve B.reverse B.backward j x) := by
      induction j generalizing x with
      | zero => exact h.backward x
      | succ j ih => exact ih (B.backward x)
    exact he k (B.future y)

/-- Before any expansion order is chosen the formal equations hold
on every tested row, in the original unweighted variables. -/
theorem Uniform.rows (h : Uniform l a P n U V W) (h₁ : ∀ s, q s 1 = 0) :
    ∀ᶠ s in l, ∀ j : ℤ, j.natAbs ≤ n s →
      ∀ (k : ℕ) (v : Fin k → X), observation (U s) (V s) j (expansion W q s k v) =
        (q s).comp (expansion W q s) k v j := by
  filter_upwards [h.2] with s hs
  intro j hj k v
  let b := FormalMultilinearSeries.id ℝ X 0 k v
  let g := (q s).comp (expansion W q s) k v
  rw [expansion, solution, solve_eq (h₁ s)]
  change observation (U s) (V s) j (W s (b,0) + W s (0,g)) = g j
  rw [map_add, (hs (b,0)).2 j hj, (hs (0,g)).2 j hj]
  exact zero_add _

/-- Use the actual update at degree k and the recursively constructed
formal response at degree m ≤ k to supply one local source test. -/
theorem Uniform.equation (h : Uniform l a P n U V W) (ha : PositiveScale l a)
    (hf : Controlled l a q) (h₀ : ∀ s, q s 0 = 0) (h₁ : ∀ s, q s 1 = 0)
    {i : ι → ℤ} (hi : ∀ᶠ s in l, (i s).natAbs ≤ n s)
    {m k : ℕ} (hk : m ≤ k) {x : ι → Sequence H} {y : ι → X} {d r : ι → ℝ}
    (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (hx : Input l a x)
    (hd : (fun s => x s - jet (expansion W q) m y s) =O[l] d)
    (hu : (fun s => observation (U s) (V s) (i s) (x s) -
      jet q k x s (i s)) =O[l] rate a (m+1/2))
    (hr : r =O[l] fun s =>
      observation (U s) (V s) (i s) (x s - jet (expansion W q) m y s)) :
    Nonempty (Equation X (Sequence H) G l a m d r) :=
  ⟨(h.solver ha hi m).equation ha hf h₀ h₁ hk hy hx hd hu hr⟩

/-- For any fixed window multiplier, construct a *single* stationary
linear solution operator and one full sequence of formal jets on that
window. Neither choice depends on the order or the observed position. -/
theorem generate [CompleteSpace X] [CompleteSpace G] {B : Trichotomy E F L R P ρ K}
    (h : SplitRight B) (hρ : 0 < ρ) (hK : 0 ≤ K) (ha : PositiveScale l a)
    (hD : 0 ≤ D) (hn : ∀ᶠ s in l, (n s:ℝ) ≤ D * window a s)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) L R (U s) (V s) (δ s))
    (hf : Controlled l a q) (h₁ : ∀ s, q s 1 = 0) :
    ∃ W, Uniform l a P n U V W ∧ Controlled l a (expansion W q) ∧
      (∀ y : ι → X, ∀ m : ℕ, 1 ≤ m → ∀ᶠ s in l, P (jet (expansion W q) m y s 0) = y s) ∧
      (∀ᶠ s in l, ∀ j : ℤ, j.natAbs ≤ n s → ∀ (k : ℕ) (v : Fin k → X),
        observation (U s) (V s) j (expansion W q s k v) =
          (q s).comp (expansion W q s) k v j) := by
  obtain ⟨W,hw⟩ := h.modes.uniform hρ hK ha hD hn hd he
  exact ⟨W,hw,hw.controlled ha hf,fun y _ hm => hw.center h₁ y hm,hw.rows h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent
