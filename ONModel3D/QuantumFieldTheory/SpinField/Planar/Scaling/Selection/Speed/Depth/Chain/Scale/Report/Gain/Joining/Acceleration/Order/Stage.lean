module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Agreement

/-! Use only three spatial margins for each iteration of the
local comparison. The terminal mask cannot be detected before
the iteration reaches it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n k j : ℕ} {P : ℕ → Set E} {Q : ℕ → Set F} {f g : ℝ → E}
open Acceleration.Bundle (Sheet get repeatAlong)
open Acceleration.Scalar (Hull embed extend)
variable {ι : Type} {a b : ι} {U : AddSubgroup (E × E)} {V : AddSubgroup (F × F)}
    {x y : ℂ → Hull (Sheet ι E)}


variable {M H J : ℕ} {C B D γ L s r : ℝ} {d : Data E F}
    {seed : ι → ℝ → F → E} {step : ℝ → E → E}
    {m m' : ℕ → Bool}


open Translation Metric

variable [CompleteSpace E] [CompleteSpace F] {R : Range E F}
    (p : Scalar.Common M C B D γ L s r d seed step)

omit [CompleteSpace E] [CompleteSpace F] in
theorem stage_analytic (m : ℕ → Bool) (n : ℕ) (ℓ : Hull (Sheet ι F) →L[ℂ] ℂ) :
    AnalyticAt ℂ (p.curve.path.approximation ℓ m n) 0 :=
  ((ℓ.differentiable.comp_differentiableOn (p.curve.path.patch.smooth m n).tilt).analyticOnNhd
    isOpen_ball 0 (mem_ball_self p.positive))

omit [CompleteSpace F] in
theorem stage_jet (h : R.Laws (3*n) n d (seed a) (seed b) step)
    (h₀ : ∀ i, seed i 0 0 = 0) (hz : step 0 0 = 0)
    (hm : ∀ j < n, m j = m' j) (ℓ ℓ' : F →L[ℝ] ℝ)
    (he : ∀ z ∈ R.low 0 0, ℓ z.1 = ℓ' z.2) :
    jet (p.curve.path.approximation (read a ℓ) m n) k =
      jet (p.curve.path.approximation (read b ℓ') m' n) k := by
  have hL := Range.localize p h h₀ hz hm
  have hs := (hL.stage n (a := 0) (j := 0) (by omega) (by omega)).start
  exact evaluate ℓ ℓ' hs (stage_analytic p m n _) (stage_analytic p m' n _) he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
