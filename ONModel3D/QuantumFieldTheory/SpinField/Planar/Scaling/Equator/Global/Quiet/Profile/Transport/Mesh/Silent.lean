module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change in the outer or inner gate can only occur where both neighbouring
holes are empty. The same observation localizes the rounding error. -/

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

theorem step_norm (i : Fin 3) : ‖step i‖ ≤ 1 := by
  simpa using box_real.mp (Construction.Displacement.step_mem i)

theorem no_mask (hu : 0 < u) (hs : ¬Active F f u w) :
    F.weight (-F.removed u w f) = 1 := by
  have he : F.removed u w f = 0 := by
    funext x
    by_cases hx : f x = 0
    · rw [Frame.removed,hx,zero_mul,Pi.zero_apply]
    have hn : 4*u ≤ ‖x-F.position w‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt fun ht => hs ⟨x,hx,by linarith only [ht,hu]⟩
    rw [Frame.removed,cut_zero hu hn,mul_zero,Pi.zero_apply]
  funext σ
  simp [Frame.weight,Frame.field,he]

theorem gate_mask (h : Gate F f u I χ) (hu : 0 < u) (hl : 128 ≤ u*exp F.t)
    (hz : ‖z‖ ≤ 1) (hne : χ (w+z) ≠ χ w) :
    F.weight (-F.removed u (w+z) f) = 1 := by
  have he : F.removed u (w+z) f = 0 := by
    funext x
    by_cases hx : f x = 0
    · rw [Frame.removed,hx,zero_mul,Pi.zero_apply]
    have hn : 4*u ≤ ‖x-F.position (w+z)‖ := by
      rw [← dist_eq_norm]
      refine le_of_not_gt fun ht => hne ?_
      have hv := dist_triangle x (F.position (w+z)) (F.position w)
      rw [Frame.position_add,dist_comm (F.position w+F.position z),dist_self_add_right] at hv
      rw [Frame.position_add] at ht
      refine (h.active x hx _ ?_).trans (h.active x hx _ ?_).symm
      · rw [Frame.position_add]
        linarith only [ht,hu]
      linarith only [ht,hu,hv,mesh_le hl,mesh_shift F hz]
    rw [Frame.removed,cut_zero hu hn,mul_zero,Pi.zero_apply]
  funext σ
  simp [Frame.weight,Frame.field,he]

theorem shiftError_zero (hρ : 0 < F.ρ) (hf : CompactSource f) (hu : 0 < u)
    (hl : 128 ≤ u*exp F.t) (hs : ¬Active F f u w) (hz : ‖z‖ ≤ 1) (X : Observable) :
    shiftError F u w z f X = 0 := by
  have h₁ : jump F u w z f = 0 := by
    funext x
    refine Classical.byContradiction fun hn => ?_
    have hh := (jump_annular (w := w) (f := f) hu hl hz x hn).2
    exact hs ⟨x,(fun he => hn (by rw [jump,he,zero_mul,Pi.zero_apply])),by linarith only [hh,hu]⟩
  have h₂ : rounded F u w z f = 0 := by
    funext x
    refine Classical.byContradiction fun hn => ?_
    have hh := (rounded_annular (w := w) (f := f) hu hl hz x hn).2
    exact hs ⟨x,(fun he => hn (by rw [rounded,he,zero_mul,Pi.zero_apply])),by linarith only [hh,hu]⟩
  rw [shiftError_eq hρ hf]
  funext σ
  simp [h₁,h₂,Frame.mask,Frame.weight,Frame.field]

theorem cellGap_zero (hρ : 0 < F.ρ) (hf : CompactSource f) (hu : 0 < u)
    (hl : 128 ≤ u*exp F.t) (hs : ¬Active F f u w) (a : Velocity) (i j : Fin 3) (Y : Observable) :
    cellGap F a u f i j w Y = 0 := by
  have he : ‖-step i‖ ≤ 1 := by rw [norm_neg]; exact step_norm i
  rw [cellGap_eq hρ hf,shiftError_zero hρ hf hu hl hs (step_norm i),
    shiftError_zero hρ hf hu hl hs he,smul_zero,smul_zero,sub_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
