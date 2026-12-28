module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Vector

/-! Local real principalization along the visits of an arbitrary
finite-dimensional analytic germ. Keep the original mesh index in
the lift, and allow the exponents to depend on the subsequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] {h : X → κ → ℝ} {x : ℕ → X} {σ : ℕ → ℕ}

theorem principalize (ha : ∀ i, AnalyticAt ℝ (fun z => h z i) 0) (hz : h 0 = 0)
    (hn : ¬∀ᶠ z in 𝓝 0, h z = 0) (hσ : Tendsto σ atTop atTop)
    (hx : Tendsto (x ∘ σ) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, Tendsto τ atTop atTop ∧
      ∃ (ι : Type) (_ : Fintype ι) (π : (ι → ℝ) → X) (a : ι →₀ ℕ) (y : ℕ → ι → ℝ),
        AnalyticAt ℝ π 0 ∧ π 0 = 0 ∧ a ≠ 0 ∧ Factored (h ∘ π) a 0 ∧
        Tendsto y (map (σ ∘ τ) atTop) (𝓝 0) ∧ ∀ᶠ n in map (σ ∘ τ) atTop, π (y n) = x n := by
  have hs : ¬∀ᶠ z in 𝓝 0, square h z = 0 :=
    fun he => hn (he.mono fun z hz => (square_zero h z).mp hz)
  exact lift ha hz (scalar (square_analytic ha) hs) hσ hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
