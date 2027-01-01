module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Test

/-! The scalar part of a retained atom is an embedded real multiple of the normalized vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Finset Translation.Vacuum
open scoped Classical

open Acceleration.Scalar
open Spherical.Projection (Canvas)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ i, G i →L[ℂ] ℂ} {ι : V →L[ℝ] ↥(c.space ℂ G)}
    (v : Space.Vacuum g c a ι d N D) (p : Space.Vacuum.Parameters (g := g) N D R C L)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem corrected (Y : ∀ i, G i →L[ℂ] Hull E)
    (e : E) (b : ℝ) {x : V} (hx : ‖x‖ ≤ R+R)
    {t : Finset (Finset g.X)} (ht : t ⊆ g.S) :
    v.atom p Y (embed E (b • e)) (.inr t) (ι x) =
      embed E (b • (adjustment g.G ((v.field p).a x) t • e)) := by
  have hc := real_correction ((v.field p).at_real hx) (v.field p).separate ht
  change correction g.G (v.field p).rank
    (fun i => ((Space.scalar c a (ι x) i).re : ℂ)) t = _ at hc
  rw [← v.restrict x] at hc
  change correction g.G (v.field p).rank (Space.scalar c a (ι x)) t •
    embed E (b • e) = _
  rw [hc,Complex.coe_smul,← map_smul,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
