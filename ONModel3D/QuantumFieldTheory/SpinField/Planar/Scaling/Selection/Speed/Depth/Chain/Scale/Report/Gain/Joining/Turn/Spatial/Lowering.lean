module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Single

/-! Read a lowered graph with the weak query at exactly the same value as the strong physical test on its original cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Slot (Mass Line)
open Calibration.High (Supply)
open Calibration.Symmetry
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Initial.Place (Invariant)
open Acceleration.Support (Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X : Supply κ Q Δ p d u η)
open MeasureTheory
open Acceleration.Start (damp measurable_damp damp_bound)
open Chart.Child (against against_point)
variable {F : Frame κ} {r : ℝ} {Y : Finset Site}

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem tested_drop (hw : η.val ≤ θ.val) {L : Space F u r Y →L[ℝ] ℝ} (hL : Tested L) :
    Tested (L.comp (Start.drop F u r Y hw)) := by
  obtain ⟨f,hf⟩ := hL
  exact ⟨N.pull id (fun w : Support.Fiber F u r Y => damp F (θ.val-η.val) w.val)
    measurable_id ((measurable_damp _ _).comp measurable_subtypeVal)
    zero_le_one (fun _ => damp_bound _ (sub_nonneg.mpr hw) _) f,fun _ => hf _⟩

variable {ℓ : ℕ}
local notation "r₀" => Subtype.val (Slot.scale X.F ℓ)

theorem lower_probe (hw : η.val ≤ θ.val) (ha : r₀/2 ≤ u) (hv : r₀/2 < 1/2)
    (W : Flow.Family) (x : Space X.F (r₀/2) r₀ {0}) :
    Cube.probe X.h X.o W (Menu.lower X.F r₀ ha hw x) =
      against ℓ X.h.fit.one θ X.o hv W x := by
  have hL : Tested (Cube.probe X.h X.o W) := ⟨_,fun _ => rfl⟩
  have h₁ : Tested ((Cube.probe X.h X.o W).comp (Menu.lower X.F r₀ ha hw)) :=
    tested_drop hw (Turn.tested_reindex _ _ (Turn.tested_reindex _ _ hL))
  have h₂ : Tested (against ℓ X.h.fit.one θ X.o hv W) :=
    Turn.tested_reindex _ _ (t := Slot.pairing X.h.fit.one hv θ W X.o (X.F.slice X.o θ.width))
      ⟨_,fun _ => rfl⟩
  refine congrFun (Calibration.Parent.on_points θ h₁ h₂ ?_) x
  intro w
  rw [ContinuousLinearMap.comp_apply,against_point,Menu.lower,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Start.drop_point,Start.includeCell_point,Turn.local_point,Cube.probe,
    Slot.pairing_point,X.F.put_slice,X.stable η,X.stable θ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted
end
