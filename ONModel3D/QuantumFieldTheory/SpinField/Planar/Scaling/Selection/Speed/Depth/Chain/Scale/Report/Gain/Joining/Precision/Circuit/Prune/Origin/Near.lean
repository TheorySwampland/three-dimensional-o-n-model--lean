module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Ball

/-! Every chart node lies within thirty-two cutoffs of a charged birth site, uniformly over old and new cases. -/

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
local notation "L₀" => lens g s a
local notation "W₀" => word a z
local notation "q₀" => ((0,s) : Sphere)
local notation "S₀" => slot g s pole hz a z
local notation "s₁" => s.val
open QFTInfra.Foundation (Point)

theorem radius_le : a.radius m u r δ ≤ (Display.spacing g a.depth).val := by
  change (Display.step m a.depth).val * a.width u r δ ≤ r * (Display.step m a.depth).val
  rw [mul_comm r]
  refine mul_le_mul_of_nonneg_left ?_ (Display.step m a.depth).property.le
  unfold Route.width
  split
  · exact mul_le_of_le_one_right g.geometry.step.le (by linarith only [g.small])
  exact mul_le_of_le_one_right g.geometry.step.le (by linarith only [g.geometry.thin])

theorem near (j : Fin (S₀).word.1) :
    ∃ i ∈ a.sites,
      dist ((S₀).point j) (Atlas.chart pole (s.val • a.center m r i)) ≤ 32 * cut g s a := by
  obtain ⟨i,hi,hd⟩ := ball g s pole hz a z j
  have hx := mul_nonneg (zero_le_one.trans g.protect)
    (((S₀).word.2 j).last_pos F.ratio_ge).le
  refine ⟨i,hi,(chart_le pole ((S₀).word.2 j).center (s.val • a.center m r i)).trans ?_⟩
  unfold cut
  linarith only [hd,hx,mul_le_mul_of_nonneg_left (radius_le g a) s.property.le]

variable (W : Window F (r*(1/2+δ)) r w B s) (hw : w ≤ 1) (h : Region g D B)
    (i : ι) (x : Atom F u (r*(1/2+δ)) r (D i))
local notation "Y₀" => slot g s pole hz (D i) x

include W hw h in
theorem bound (j : Fin (Y₀).word.1) : QFTInfra.Foundation.radius ((Y₀).word.2 j).center ≤ 2 := by
  obtain ⟨p,hp,he⟩ := ball g s pole hz (D i) x j
  obtain ⟨b,hb,hb'⟩ := h.inside i p hp
  let y := ((Y₀).word.2 j).center
  let c := (D i).center m r p
  have hc : ‖c‖ + (D i).radius m u r δ ≤ ‖r • embed b‖ + (v₀) := by
    change ‖c - r • embed b‖ + _ ≤ _ at hb'
    linarith only [hb',norm_le_norm_sub_add c (r • embed b)]
  have hh := (mul_le_mul_of_nonneg_left hc s.property.le).trans (W.inside b hb)
  rw [mul_add,← norm_smul_of_nonneg s.property.le] at hh
  refine (Current.Multiple.radius_le_norm _).trans (mul_le_of_le_one_right (by norm_num) ?_)
  have ht := mul_nonneg (zero_le_one.trans g.protect)
    (((Y₀).word.2 j).last_pos F.ratio_ge).le
  change ‖y - s.val • c‖ + _ < _ at he
  change ‖y‖ ≤ 1
  linarith only [norm_le_norm_sub_add y (s.val • c),he,hh,ht,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
