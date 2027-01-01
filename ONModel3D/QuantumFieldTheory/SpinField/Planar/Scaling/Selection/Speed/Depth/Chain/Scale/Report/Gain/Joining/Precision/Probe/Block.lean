module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Respect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Emission

/-! Evaluate a polynomial mass against any Borel table specified at its nonvanishing ordinary atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)
open Letter.Period.Magnetic.Initial (Layout Good Polynomial Reads)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block compact)
open Letter.Period.Magnetic.Initial.Place (Valid)
open Stress.Multiple.Expansion.Window (Block)
open QFTInfra.Foundation (Point Config)
open Metric (closedBall)
variable {q d : ℝ} (g : Layout F u q) (p : Polynomial q)
    {K : Interaction.Kernel 2}


theorem evaluate (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (L : Table.Map (Slot.Local F u)) (H : Mobius.Table → ℝ)
    (hh : ∀ x : Config 2 p.n, Good q x → (∀ i, p.test (p.color i) (x i) ≠ 0) →
      N.eval _ (Slot.point θ (g.diagram p.color x)) L =
        (∏ i, (g.unitAt x i).val^d) * H (Mobius.Table.monic p.color x)) :
    N.eval _ (p.mass g hw) L = integrate (Letter.Period.Magnetic.Initial.Window.block p) H := by
  let J : Config 2 p.n → ℝ := fun x =>
    (∏ i, (g.unitAt x i).val^d)⁻¹ * N.eval _ (Slot.point θ (g.diagram p.color x)) L
  have hp (x : Config 2 p.n) : (∏ i, (g.unitAt x i).val^d) ≠ 0 :=
    (prod_pos fun i _ => Real.rpow_pos_of_pos (g.unitAt x i).property d).ne'
  refine (Letter.Period.Magnetic.Initial.Window.evaluate (g := g) p hw
    (f := fun Y => N.eval _ Y L) ⟨L,fun _ => rfl⟩ J
    (fun x _ => (mul_inv_cancel_left₀ (hp x) _).symm)).trans ?_
  change _ = ∫ x : Config 2 p.n, H (Mobius.Table.monic p.color x) * ∏ i, p.test (p.color i) (x i)
  refine integral_congr_ae ?_
  filter_upwards [ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config p.n] with x hx
  change J x * (∏ i, p.test (p.color i) (x i)) = _
  by_cases he : (∏ i, p.test (p.color i) (x i)) = 0
  · rw [he,mul_zero,mul_zero]
  have hn (i) := prod_ne_zero_iff.mp he i (mem_univ _)
  have hg : Good q x := Letter.Period.Magnetic.Initial.good x hx fun i =>
    mem_closedBall_zero_iff.mp (p.support _ (subset_tsupport _ (hn i)))
  dsimp only [J]
  rw [hh x hg hn,inv_mul_cancel_left₀ (hp x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
