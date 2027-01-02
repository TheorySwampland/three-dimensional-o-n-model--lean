module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Word

/-! Use a common low cutoff at each birth scale, including the narrower letter slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial.Place (act compose Valid)
open Recovery.Seed (act_compose)
open Support (Fiber)
open Slot (Local)
open Mark.Tree (nodes mem_nodes)
open Critical (Spacing)
open Display (step spacing frame Window)
open Circuit.Action (Port)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ ι : Type} {F G : Frame κ} {u r H δ w : ℝ} {m n : ℕ}
    (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ)
    (s : Spacing) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (a : Route) (z : Atom F u (r*(1/2+δ)) r a)
    {B : Finset Site} {D : ι → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1150000

def lens : Sphere := compose (0,s) (nativeFrame g a)

def cut := s.val * (Display.spacing g a.depth).val / 16

theorem cut_pos : 0 < cut g s a :=
  div_pos (mul_pos s.property (Display.spacing g a.depth).property) (by norm_num)

include l in
theorem cut_small (hs : s.val ≤ 1) : cut g s a ≤ 1/8 := by
  have h : s.val * (Display.spacing g a.depth).val ≤ 1 :=
    (mul_le_of_le_one_left (Display.spacing g a.depth).property.le hs).trans (Display.scale_le g l _)
  unfold cut
  linarith only [h]

include l in
theorem min_scale : (Display.spacing g a.depth).val ≤ (nativeFrame g a).2.val := by
  have hr : r * (Display.step m a.depth).val ≤ (Display.step m a.depth).val :=
    mul_le_of_le_one_left (Display.step m _).property.le l.small
  unfold nativeFrame
  split
  · exact le_rfl
  exact hr

include l in
theorem cut_fine : 16*cut g s a ≤ (lens g s a).2.val := by
  change 16 * (s.val * (Display.spacing g a.depth).val / 16) ≤ s.val * (nativeFrame g a).2.val
  linarith only [mul_le_mul_of_nonneg_left (min_scale g l a) s.property.le]

include l in
theorem lattice (hs : ∃ p : ℤ, s.val = F.period^p) :
    ∃ p : ℤ, (lens g s a).2.val = F.period^p := by
  have h : ∃ p : ℤ, (nativeFrame g a).2.val = F.period^p := by
    unfold nativeFrame
    split
    · exact Display.period g l _
    obtain ⟨p,hp⟩ := g.period
    refine ⟨p * (a.depth:ℤ),?_⟩
    change ((Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)⁻¹)^a.depth = _
    rw [hp,zpow_mul,zpow_natCast]
  obtain ⟨p,hp⟩ := hs
  obtain ⟨q,hq⟩ := h
  exact ⟨p+q,by
    change s.val * (nativeFrame g a).2.val = _
    rw [hp,hq,zpow_add₀ F.period_pos.ne']⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
