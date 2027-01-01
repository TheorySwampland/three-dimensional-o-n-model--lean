module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Expand the exact physical field of the commutator as the difference
of the two rounded increments. The velocity is sampled at the neighbour. -/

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

open Rigid.Special.Source.Deformation (field_scale)
open Selection.Observation.Estimate.Discrete (diff)
open Current.Lattice.Sector (box_real)

def volumeCell (F : Frame) := ((exp F.t)^3)⁻¹

def speedAt (F : Frame) (a : Velocity) (j : Fin 3) (w : Site) := a.value (F.position w) j

theorem speedAt_eq (F : Frame) (a : Velocity) (j : Fin 3) (r w z : Site) :
    a.field F (F.position r) j (w-r+z) = speedAt F a j (w+z) := by
  rw [Velocity.field,speedAt,← Frame.position_add,← add_assoc,add_sub_cancel]

theorem rounded_eq (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (j : Fin 3) (w z : Site) (x : Point 2) :
    let r := siteAt F x
    f x * ((F.clip u (w-r+z)-F.clip u (w-r)) * a.field F (F.position r) j (w-r+z)) =
      volumeCell F * (speedAt F a j (w+z) * rounded F u w z f x) := by
  intro r
  rw [speedAt_eq,Frame.clip,Frame.clip,Frame.position_add,Frame.position_sub]
  unfold volumeCell rounded cutStep r
  ring

theorem weight_expansion (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (i j : Fin 3) (w : Site) :
    fieldWeight F a u f i j w =
      (volumeCell F * (exp F.t/2)) •
        (speedAt F a j (w+step i) • rounded F u w (step i) f -
         speedAt F a j (w-step i) • rounded F u w (-step i) f) := by
  have he : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,exp_neg]
  funext x
  rw [fieldWeight,rowWeight,Count.commutator_eq,he]
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [sub_eq_add_neg (w-siteAt F x) (step i),sub_eq_add_neg w (step i),
    mul_left_comm (f x) (exp F.t/2),mul_sub,rounded_eq,rounded_eq]
  ring

theorem field_expansion (hρ : 0 < F.ρ) (hf : CompactSource f)
    (a : Velocity) (u : ℝ) (i j : Fin 3) (w : Site) :
    F.field (fieldWeight F a u f i j w) =
      (volumeCell F * (exp F.t/2)) •
        (speedAt F a j (w+step i) • F.field (rounded F u w (step i) f) -
         speedAt F a j (w-step i) • F.field (rounded F u w (-step i) f)) := by
  rw [weight_expansion,field_scale,Frame.field_sub hρ
    ((rounded_compact hf ..).integrable.smul _) ((rounded_compact hf ..).integrable.smul _),
    field_scale,field_scale]

def adjacent (F : Frame) (u : ℝ) (w z : Site) (f : Point 2 → ℝ) (Y : Observable) :=
  coveredSite F u f Y w - F.mask u (w+z) f (translateMark w Y)

def cellTerm (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (i j : Fin 3)
    (w : Site) (Y : Observable) :=
  (volumeCell F * (exp F.t/2)) •
    (speedAt F a j (w+step i) • adjacent F u w (step i) f Y -
     speedAt F a j (w-step i) • adjacent F u w (-step i) f Y)

def cellGap (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ) (i j : Fin 3)
    (w : Site) (Y : Observable) :=
  coveredSite F u f Y w * F.field (fieldWeight F a u f i j w) - cellTerm F a u f i j w Y

theorem cellGap_eq (hρ : 0 < F.ρ) (hf : CompactSource f)
    (a : Velocity) (u : ℝ) (i j : Fin 3) (w : Site) (Y : Observable) :
    cellGap F a u f i j w Y =
    (volumeCell F * (exp F.t/2)) •
      (speedAt F a j (w+step i) • shiftError F u w (step i) f (translateMark w Y) -
       speedAt F a j (w-step i) • shiftError F u w (-step i) f (translateMark w Y)) := by
  rw [cellGap,cellTerm,field_expansion hρ hf,mul_smul_comm,mul_sub,mul_smul_comm,
    mul_smul_comm,← smul_sub,sub_sub_sub_comm,← smul_sub,← smul_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
