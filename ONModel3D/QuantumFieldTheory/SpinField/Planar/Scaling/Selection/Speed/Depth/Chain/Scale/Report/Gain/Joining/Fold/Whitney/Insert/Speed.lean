module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Double.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Secant

/-! A single physical observation determines the limiting derivative at the origin and the window estimate for the measured speed. Both the inserted comparison and the final renewal use this same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling.Observed

open Filter Asymptotics Module Meet Network
open Selection.Path (origin)
open Selection.Path.Series (Family origin_deriv)
open scoped Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {l : Filter ℕ} {w w₀ J : ℕ → ℝ} {β : Flow.Wide}
    {H Λ : Type*} [NormedAddCommGroup H] {m : ℕ}
    {b : Basis (Fin m) ℝ X} {f : Fin m → MvPowerSeries (Fin m) ℂ}
    {h : X → H} {Z : X → Table.Map F.Tone} {read : Λ → X} {step : Λ → Λ}
    {x : ℕ → X} {v : Family ℕ X X}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction} {C : ℝ}
    (e : Observed l w J F β r z p C b f h Z read step x v)

include e

theorem flat_drift (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0) :
    Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0) := by
  apply Selection.Path.Series.operator_limit
  intro y
  simp only [origin_deriv,_root_.zero_apply]
  exact e.view.drift.flat hz hf y 1 le_rfl

theorem uniform_speed (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hnext : (fun t => w (t+1)) =O[l] w)
    (hu : Depth.Uniform l w₀ 2) (hn : ∀ n, 0 ≤ w₀ n)
    (he : w = Radial.Measured.cost x w₀ 1)
    (ht : Tendsto (fun n => origin (v n).derivSeries) l (𝓝 0)) :
    Depth.Uniform l w 4 := by
  have h₂ (s : ℕ) : ‖x s‖ ≤ w s := by
    rw [he,Radial.Measured.cost,Meet.scale,pow_one]
    exact le_add_of_nonneg_right (hn _)
  have h₃ := Fold.Lag.Recenter.jump hw (Eventually.of_forall h₂)
    e.bounded e.shift ht e.next
  exact Fold.Lag.Recenter.uniform hw hJ hnext hu hn he h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Coupling.Observed
end
