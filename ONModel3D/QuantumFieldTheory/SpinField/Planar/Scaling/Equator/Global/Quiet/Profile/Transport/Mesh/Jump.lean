module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact physical cutStep and the rounded cutStep have a common
annulus of support. Their difference costs two mesh factors. -/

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

def jump (F : Frame) (u : ℝ) (w z : Site) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * cutStep u (F.position w-x) (F.position z)

def rounded (F : Frame) (u : ℝ) (w z : Site) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * cutStep u (F.position w-F.position (siteAt F x)) (F.position z)

def meshSize (F : Frame) := 1/exp F.t

theorem mesh_pos (F : Frame) : 0 < meshSize F := by unfold meshSize; positivity

theorem mesh_le (hl : 128 ≤ u*exp F.t) : 128*meshSize F ≤ u := by
  rw [meshSize,← mul_div_assoc,mul_one,div_le_iff₀ (exp_pos _)]
  exact hl

theorem mesh_shift (F : Frame) (hz : ‖z‖ ≤ 1) : ‖F.position z‖ ≤ meshSize F := by
  rw [Frame.position_norm]
  exact div_le_div_of_nonneg_right hz (exp_pos _).le

theorem mesh_offset (F : Frame) (x : Point 2) : dist (F.position (siteAt F x)) x ≤ meshSize F :=
  (F.position_dist x).trans_eq (by rw [meshSize,exp_neg,one_div])

theorem jump_eq (F : Frame) (u : ℝ) (w z : Site) (f : Point 2 → ℝ) :
    jump F u w z f = F.removed u (w+z) f - F.removed u w f := by
  funext x
  rw [jump,cutStep,Pi.sub_apply,Frame.removed,Frame.removed,Frame.position_add,
    ← mul_sub,← Insertion.cut_neg u (x-_),← Insertion.cut_neg u (x-_),
    neg_sub,neg_sub,add_sub_right_comm]

theorem jump_compact (hf : CompactSource f) (F : Frame) (u : ℝ) (w z : Site) :
    CompactSource (jump F u w z f) := by
  rw [jump_eq]
  exact (hf.removed ..).sub (hf.removed ..)

theorem rounded_compact (hf : CompactSource f) (F : Frame) (u : ℝ) (w z : Site) :
    CompactSource (rounded F u w z f) := by
  let g (t : Site) := cutStep u (F.position w-F.position t) (F.position z)
  have hg : Measurable (fun x => g (siteAt F x)) :=
    (measurable_of_countable g).comp (site_measurable F)
  have hb (t : Site) : ‖g t‖ ≤ 1 := by
    unfold g cutStep
    rw [Real.norm_eq_abs]
    obtain ⟨ha,hb⟩ := cut_mem u (F.position w-F.position t+F.position z)
    obtain ⟨hc,hd⟩ := cut_mem u (F.position w-F.position t)
    exact abs_le.mpr ⟨by linarith only [ha,hd],by linarith only [hb,hc]⟩
  exact ⟨hf.integrable.mul_bdd hg.aestronglyMeasurable (.of_forall fun x => hb (siteAt F x)),
    hf.compact.mul_right⟩

theorem jump_le (hf : PositiveSource f B) (h : Edge K) (hk : 0 < K) (hu : 0 < u)
    (hz : ‖z‖ ≤ 1) (x : Point 2) :
    |jump F u w z f x| ≤ B*(K/u*meshSize F) := by
  rw [jump,abs_mul,abs_of_nonneg (hf.range x).1]
  exact mul_le_mul (hf.range x).2 (cutStep_le h hk hu _ (mesh_shift F hz)) (abs_nonneg _)
    ((hf.range x).1.trans (hf.range x).2)

theorem rounded_le (hf : PositiveSource f B) (h : Mixed K) (hk : 0 < K) (hu : 0 < u)
    (hz : ‖z‖ ≤ 1) (x : Point 2) :
    |(rounded F u w z f - jump F u w z f) x| ≤ B*(K/u^2*meshSize F*meshSize F) := by
  rw [Pi.sub_apply,rounded,jump,← mul_sub,abs_mul,abs_of_nonneg (hf.range x).1]
  refine mul_le_mul (hf.range x).2 (mixed_le h hk hu ?_ (mesh_shift F hz)) (abs_nonneg _)
    ((hf.range x).1.trans (hf.range x).2)
  rw [sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
  exact mesh_offset F x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
