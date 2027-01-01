module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opening a small aperture inside a blank region is exact. For a
larger aperture containing that region, first blanking the inner
source and then the rest gives the original outer mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}

theorem nested_small (hu : 0 < b) (hb : 4*b ≤ u) (F : Frame) (z : Site)
    (f : Point 2 → ℝ) (X : Observable) : F.mask b z (F.blank u z f) X = X := by
  have he : F.removed b z (F.blank u z f) = 0 := by
    funext p
    rw [Frame.removed]
    rcases le_total (4*b) ‖p - F.position z‖ with hi|hi
    · rw [cut_zero hu hi,mul_zero]; rfl
    rw [Frame.blank,Pi.sub_apply,Frame.removed,cut_one (by linarith only [hb,hu]) (hi.trans hb),
      mul_one,sub_self,zero_mul]
    rfl
  funext σ
  simp only [Frame.mask,he,neg_zero,Frame.weight,Frame.field,Pi.mul_apply,Pi.zero_apply,
    zero_mul,integral_zero,exp_zero,mul_one]

theorem nested_removed (hu : 0 < u)
    (hr : dist (F.position z) (F.position w) + 4*u ≤ r) (f : Point 2 → ℝ) :
    F.removed r z (F.blank u w f) = F.removed r z f - F.removed u w f := by
  funext p
  simp only [Frame.removed,Frame.blank,Pi.sub_apply]
  rcases le_total (4*u) ‖p - F.position w‖ with hi|hi
  · simp only [cut_zero hu hi,mul_zero,sub_zero]
  have he := dist_triangle p (F.position w) (F.position z)
  rw [dist_comm (F.position w) (F.position z)] at he
  rw [← dist_eq_norm] at hi
  have hv : ‖p - F.position z‖ ≤ r := by
    rw [← dist_eq_norm]
    linarith only [he,hi,hr]
  have hd : 0 ≤ dist (F.position z) (F.position w) := dist_nonneg
  rw [cut_one (by linarith only [hu,hr,hd]) hv,mul_one,mul_one]

theorem nested_large (hρ : 0 < F.ρ) (hu : 0 < u)
    (hr : dist (F.position z) (F.position w) + 4*u ≤ r) (hf : CompactSource f) (X : Observable) :
    F.mask u w f (F.mask r z (F.blank u w f) X) = F.mask r z f X := by
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]
  funext σ
  simp only [Frame.mask,Pi.mul_apply,Frame.weight,hn,nested_removed hu hr,
    Frame.field_sub hρ (hf.removed F r z).integrable (hf.removed F u w).integrable,
    Pi.sub_apply,mul_assoc,← exp_add]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
