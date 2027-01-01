module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Integral.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mask.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Replace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Common integration gate for the plain and the marked identities.
The gate is exactly one around the active field and zero outside
the chosen summation box. -/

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

structure Gate (F : Frame) (f : Point 2 → ℝ) (u : ℝ) (I : Finset Site) (χ : Site → ℝ) : Prop where
  active : ∀ x, f x ≠ 0 → ∀ z, dist x (F.position z) ≤ 34*u → χ z = 1
  support : ∀ z ∉ I, χ z = 0

theorem Gate.inside (h : Gate F f u I χ) (hx : f x ≠ 0)
    (hz : dist x (F.position z) ≤ 34*u) : z ∈ I :=
  Classical.byContradiction fun he => one_ne_zero ((h.active _ hx _ hz).symm.trans (h.support z he))

theorem Gate.near (h : Gate F f u I χ) (hu : 128 ≤ u*exp F.t) (hx : f x ≠ 0)
    (hw : w ∈ Count.annulus (core F u)) :
    siteAt F x + w ∈ I ∧ χ (siteAt F x + w) = 1 := by
  let z := siteAt F x
  have h₀ : exp (-F.t) ≤ u :=
    (by rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
        linarith only [hu])
  have h₁ : dist x (F.position z) ≤ u :=
    (dist_comm ..).le.trans ((F.position_dist x).trans h₀)
  have h₂ : ‖F.position w‖ ≤ 32*u := by
    rw [Frame.position_norm,div_le_iff₀ (exp_pos _),mul_assoc]
    exact Count.inner_outer hu hw
  have he : dist x (F.position (z+w)) ≤ 34*u := by
    rw [Frame.position_add]
    have ht := dist_triangle x (F.position z) (F.position z + F.position w)
    rw [dist_self_add_right] at ht
    linarith only [ht,h₁,h₂,norm_nonneg (F.position w)]
  exact ⟨h.inside hx he,h.active _ hx _ he⟩

def outer (F : Frame) (L : ℝ) (z : Site) := Insertion.cut L (F.position z)

theorem outer_support (hL : 0 < L) {z : Site} (hz : z ∉ box (F.extent L)) :
    outer F L z = 0 :=
  (mul_eq_zero.mp ((F.clip_cut hL).support z hz)).resolve_right (by positivity)

theorem outer_gate (h : Regular B D M f ω) (F : Frame)
    (hL : 0 < L) (hD : D+34*u ≤ L) :
    Gate F f u (box (F.extent L)) (outer F L) := by
  refine ⟨?_,fun _ hz => outer_support hL hz⟩
  intro p hp z hz
  have he : ‖p‖ < D := not_le.mp (fun hd => hp (h.support _ hd))
  have ht := norm_le_norm_add_norm_sub p (F.position z)
  rw [dist_eq_norm] at hz
  exact Insertion.cut_one (x := F.position z) hL (by linarith only [he,ht,hz,hD])

theorem inner_gate (h : Regular B D M f ω) (F : Frame)
    (hL : 0 < L) (hD : D+34*u ≤ L) (hr : 0 < r) (hr' : r ≤ L)
    (hz : ∀ p, ‖p‖ ≤ 4*r+34*u → f p = 0) :
    Gate F f u (box (F.extent L)) (outer F L - outer F r) := by
  have he := outer_gate h F hL hD
  constructor
  · intro p hp z hi
    have hw := norm_le_norm_add_norm_sub (F.position z) p
    rw [← dist_eq_norm,dist_comm] at hw
    have hh : 4*r ≤ ‖F.position z‖ :=
      le_of_not_gt fun h' => hp (hz p (by linarith only [hw,h',hi]))
    rw [Pi.sub_apply,he.active _ hp _ hi,outer,cut_zero hr hh,sub_zero]
  intro z hi
  have hs : F.extent r ≤ F.extent L := Nat.ceil_mono (by gcongr)
  rw [Pi.sub_apply,he.support _ hi,outer_support hr (fun he' => hi (Cut.box_subset hs he')),sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
