module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Law

/-! Chart compatibility of the actual law on the admissible support. Coincidences vanish in both coordinate systems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical.Interaction (Kernel)
open Atlas (chart unit unit_pos change openDomain north north_norm)
open UniqueCFT.Kelvin (inv inv_inv)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {n : ℕ}
    {x : Fin n → Point 2} {z w : Atlas.Space}

open Letter.Period.Magnetic.Short (locations units)

theorem agree (hex : Spherical.Moment.Exchangeable K)
    (hk : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x}) (h : Critical.Interaction.Conformal K δ)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    Compatible (Grade.law K δ) (induced (Grade.law K δ) z w) z w := by
  intro v hv
  rw [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lift_word]
  change moment (Grade.law K δ) (place z w v) = moment (Grade.law K δ) v
  rw [Grade.Raw.law_entry hex,Grade.Raw.law_entry hex,location,tags]
  by_cases he : Function.Injective (locations v)
  · erw [ite_eq_left he,ite_eq_left (injective hz hw he hv),charges,mul_assoc,
      scalar h hk _ hz hw he hv]
  have hn : ¬Function.Injective (change z w ∘ locations v) :=
    fun hi => he (fun _ _ hj => hi (congrArg (change z w) hj))
  erw [ite_eq_right he,ite_eq_right hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
