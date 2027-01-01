module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel

/-! Restore the amplitude of a scaled background without changing the localization radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000


variable (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (H : Layers A) (d : ℕ)

theorem scale (b : ℝ) (f : Test A N) :
    posterior hc hp N d (b • H) f = b^d • posterior hc hp N d H f := by
  rw [← Update.response_apply,← Update.response_apply]
  have he : Update.response hc hp N d (fun _ => b • H) =
      b^d • Update.response hc hp N d (fun _ => H) :=
    (Update.Power.response_form hc hp N d).scale b H
  rw [he,LinearMap.smul_apply]

theorem norm_restore (q : Letters A) (hk : 0 < k) (hD : 0 < D) (f : Test A N) :
    normAt q k (posterior hc hp N d H f) =
      D^d * normAt q k (posterior hc hp N d (D⁻¹ • H) f) := by
  rw [← abs_of_pos (pow_pos hD d),← norm_scale q hk,← scale,smul_inv_smul₀ hD.ne']

theorem difference_restore (q : Letters A) (hk : 0 < k) (hD : 0 < D) (hs : M ≤ N)
    (f : Test A M) :
    normAt q k (posterior hc hp N d H (lift hs f) - lift hs (posterior hc hp M d H f)) =
      D^d * normAt q k (posterior hc hp N d (D⁻¹ • H) (lift hs f) -
        lift hs (posterior hc hp M d (D⁻¹ • H) f)) := by
  rw [← abs_of_pos (pow_pos hD d),← norm_scale q hk,smul_sub,← map_smul,← scale,← scale,
    smul_inv_smul₀ hD.ne']

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
