module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Upper
import Mathlib.Tactic.Linarith

/-! Translation of a density in space is implemented by pulling
the reading back along the inverse field motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius Scales)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open Disk (shiftKeeps)
open Inversion (denominator denominator_pos)
open scoped Topology ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ d A B : ℝ} {w : ℂ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

def relocate (hc : Stress.ConformalLaw Q Δ) (w : ℂ) :
    Lp ℝ 2 Q.toMeasure →ₗᵢ[ℝ] Lp ℝ 2 Q.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (shiftKeeps hc w).symm.preserving

theorem relocate_reading (hc : Stress.ConformalLaw Q Δ) (w : ℂ)
    (hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ) (f : RealTest) :
    relocate hc w (reading hu f) = reading hu (shift w f) := by
  apply Lp.ext
  let k := (shiftKeeps hc w).symm
  refine (Lp.coeFn_compMeasurePreserving _ k.preserving).trans
    ((k.preserving.quasiMeasurePreserving.ae_eq_comp (reading_ae hu f)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (reading_ae hu _).symm
  funext y
  change c * y (SchwartzMap.compSubConstCLM ℝ (-planeLift w) (componentTest 0 f)) =
    c * y (componentTest 0 (shift w f))
  refine congrArg (c * ·) (congrArg y (SchwartzMap.ext fun z => ?_))
  rw [SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,componentTest_apply,componentTest_apply,
    shift_apply]

theorem reads (hc : Stress.ConformalLaw Q Δ) (w : ℂ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A) (hX : DensityReads hu (future.indicator F) X) :
    DensityReads hu (future.indicator (moved w F)) (relocate hc w X) := by
  have hh : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  refine ⟨_,_,exhaust (le_refl ‖w‖) (by linarith only [hΔ.2]) h hA,?_⟩
  exact (((relocate hc w).continuous.tendsto _).comp
    (hX.limit hh h.exhaust)).congr fun n => relocate_reading hc w hu _

theorem relocate_ae (hc : Stress.ConformalLaw Q Δ) (w : ℂ) (X : Lp ℝ 2 Q.toMeasure) :
    ⇑(relocate hc w X) =ᵐ[Q.toMeasure] ⇑X ∘ (moveEquiv (planeLift w)).symm :=
  Lp.coeFn_compMeasurePreserving _ (shiftKeeps hc w).symm.preserving

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate
