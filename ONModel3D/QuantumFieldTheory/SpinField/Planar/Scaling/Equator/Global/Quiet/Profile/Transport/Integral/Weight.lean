module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Gate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reindex one off-grid commutator by its absolute tensor site.
The gate can be inserted exactly while the point is in the source. -/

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

def rowWeight (F : Frame) (a : Velocity) (u : ℝ) (i j : Fin 3) (z w : Site) :=
  Count.commutator (spacing F.t) i (F.clip u) (a.field F (F.position z) j) (w-z)

def fieldWeight (F : Frame) (a : Velocity) (u : ℝ) (f : Point 2 → ℝ)
    (i j : Fin 3) (w : Site) (x : Point 2) :=
  f x * rowWeight F a u i j (siteAt F x) w

theorem rowWeight_support (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hw : w-z ∉ Count.annulus (core F u)) :
    rowWeight F a u i j z w = 0 :=
  F.surface_support hu hl _ _ hw

theorem weighted_sum (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (a : Velocity) (i j : Fin 3) (x : Point 2) (Y : Site → Observable) :
    let z := siteAt F x
    ∑ w ∈ I, χ w • (fieldWeight F a u f i j w x • Y w) =
      f x • ∑ e ∈ Count.annulus (core F u),
        Count.commutator (spacing F.t) i (F.clip u) (a.field F (F.position z) j) e • Y (z+e) := by
  intro z
  by_cases hx : f x = 0
  · simp [fieldWeight,hx]
  let s := Count.annulus (core F u)
  have hs : s.image (z+·) ⊆ I := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hw
    exact (h.near hl hx he).1
  rw [← Finset.sum_subset hs (f := fun w => χ w • (fieldWeight F a u f i j w x • Y w)) ?_,
    Finset.sum_image (fun _ _ _ _ he => add_left_cancel he),Finset.smul_sum]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hh : χ (z+e) = 1 := (h.near hl hx he).2
    simp only [hh,one_smul,fieldWeight,rowWeight,z,add_sub_cancel_left,mul_smul]
  intro w _ hw
  have hm : w-z ∉ s := fun he => hw (Finset.mem_image.mpr ⟨w-z,he,add_sub_cancel ..⟩)
  rw [fieldWeight,rowWeight_support hu hl (z := siteAt F x) hm,mul_zero,zero_smul,smul_zero]

def coveredSite (F : Frame) (u : ℝ) (f : Point 2 → ℝ) (Y : Observable) (w : Site) :=
  F.mask u w f (translateMark w Y)

theorem weighted_layer (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (a : Velocity) (i j : Fin 3) (x : Point 2) (Y : Observable) :
    let z := siteAt F x
    ∑ w ∈ I, χ w • (fieldWeight F a u f i j w x • (coveredSite F u f Y w * F.point x)) =
      f x • Mask.openedLayer F u z f (x-F.position z) Y
        (Count.commutator (spacing F.t) i (F.clip u) (a.field F (F.position z) j)) := by
  intro z
  rw [weighted_sum h hu hl]
  refine congrArg (f x • ·) (Finset.sum_congr rfl fun e _ => ?_)
  have he : translateMark z (F.point (x-F.position z)) = F.point x := by
    rw [← Frame.point_shift,sub_add_cancel]
  simp only [Mask.layerTerm,he,coveredSite,Frame.mask]
  rw [mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
