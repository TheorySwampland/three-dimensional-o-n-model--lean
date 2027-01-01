module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The forward displacement of the hole keeps the tensor site fixed.
Its first-order term and the rounding correction use the same guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Equator.Quiet.Profile.Price (Exponential envelope Hole)
open Insertion (Pricing expense)
variable {P : Pricing F.ν B} {G : Point 2 → ℝ} {q₀ : Hole}

theorem field_neg (F : Frame) (G : Point 2 → ℝ) : F.field (-G) = -F.field G := by
  funext σ
  simp only [Frame.field,Pi.neg_apply,neg_mul,integral_neg]

theorem jump_weight (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ) (w z : Site) :
    F.weight (-F.removed u (w+z) f) =
      F.weight (-F.removed u w f) * F.weight (-jump F u w z f) := by
  funext σ
  rw [jump_eq,Pi.mul_apply,Frame.weight,Frame.weight,Frame.weight,field_neg,field_neg,field_neg,
    Frame.field_sub hρ (hf.removed ..).integrable (hf.removed ..).integrable,
    Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,Pi.sub_apply,← exp_add]
  congr 1
  ring

def shiftError (F : Frame) (u : ℝ) (w z : Site) (f : Point 2 → ℝ) (X : Observable) :=
  F.mask u w f X * F.field (rounded F u w z f) -
    (F.mask u w f X - F.mask u (w+z) f X)

theorem shiftError_eq (hρ : 0 < F.ρ) (hf : CompactSource f) (u : ℝ) (w z : Site) (X : Observable) :
    let J := jump F u w z f
    shiftError F u w z f X =
      F.mask u w f (X * F.field (rounded F u w z f - J)) +
      F.mask u w f (X * (F.weight (-J)-1-F.field (-J))) := by
  intro J
  unfold shiftError Frame.mask J
  rw [jump_weight hρ hf,Frame.field_sub hρ (rounded_compact hf ..).integrable
    (jump_compact hf ..).integrable,field_neg]
  ring

theorem shiftError_paid (hq : F.Fits q₀ (u/2)) (hr : F.Ready P u) (hf : PositiveSource f B)
    (hj : Perturbation F u q₀.x (jump F u q₀.x z f) B e)
    (hm : Perturbation F u q₀.x (rounded F u q₀.x z f - jump F u q₀.x z f) B b) :
    Paid (F.region q₀.x u) (F.site f) (shiftError F u q₀.x z f q₀.value)
      (P.A*q₀.charge*((b+e^2)*(P.C+P.C))) := by
  rw [shiftError_eq hr.smooth hf.toCompactSource]
  exact ((hm.first hq hr hf).add (hj.neg.error hq hr hf)).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
