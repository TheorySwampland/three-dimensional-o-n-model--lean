module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Measured.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Cost
import Mathlib.Tactic.Positivity

/-! Keep the initial inverse estimate separate from the enlarged
edge constant. This lets the cost of the microscopic adjustment
be paid once before the choice of stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Tower
open QFTInfra.Foundation (Point)

namespace Measured

variable {I E W E' W' G : Type} [TopologicalSpace I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x v : I} {N n b : ℕ} {γ δ σ k e c C R K H D τ : ℝ}
    {f : Course I E W} {g : Course I E' W'}

structure Cover (f : Course I E W) (b n : ℕ) (v : I) (γ c C K e H R : ℝ) : Prop where
  initial : f.Fits b n v γ c C K e
  growth : ∃ C₀, Realizes b γ c C₀ f.q f.s (f.T n v) ∧ Carrier.charge f.s R H (2*C₀) ≤ C

variable {A B : W →L[ℝ] G} {T : Carrier.State W G →L[ℝ] Carrier.State W G}
    {z : Point 2}

omit [TopologicalSpace I] in
theorem Cover.aligned (w : Cover f b n v γ c C K e H R)
    (hb : 0 < b) (hγ : 3 ≤ γ) (hr : 0 ≤ R)
    (hA : ‖A‖ ≤ H) (hB : ‖B‖ ≤ H)
    (hT : Carrier.Aligned f.q f.s (f.T n v z) T z ((b:ℝ)^(-γ)) c R) (hd : Carrier.Blind T) :
    Carrier.Aligned f.q f.s (f.T n v z) (Carrier.change A B T) z ((b:ℝ)^(-γ)) c C := by
  obtain ⟨C₀,⟨k,hq,hs,ht⟩,hc⟩ := w.growth
  have hm : ∀ y : E, ‖z‖ ≤ c → (b:ℝ)^(-γ)*‖y‖ ≤ 2*C₀*‖f.q (f.T n v z (f.s y))‖ := by
    intro y hz
    rw [← hq,← ht,← hs]
    exact Carrier.lower_kernel k (absorbs (by exact_mod_cast hb) hγ) (by positivity) y hz
  exact (hT.transform hr (by positivity) hA hB hd hm).relax (by positivity) le_rfl hc

omit [TopologicalSpace I] in
theorem cover (hf : f.Fits b n v γ c C K e) (hD : C ≤ D) (hk : Carrier.charge f.s R H (2*C) ≤ D)
    {c' : ℝ} (hc : c' ≤ c) : Cover f b n v γ c' D K e H R :=
  ⟨hf.change hc hD,C,hf.cell.relax hc le_rfl,hk⟩

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
