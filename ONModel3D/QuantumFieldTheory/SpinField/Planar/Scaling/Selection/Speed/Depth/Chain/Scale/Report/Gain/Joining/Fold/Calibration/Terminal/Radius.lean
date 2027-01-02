module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Confinement
import Mathlib.Tactic.Linarith

/-! Combine the translated bottom anchor and the fixed terminal cube. The bound has no dependence on skipped parent levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (tile_dist index_mem center)
open Precision.Circuit.Prune.Display (step)
open Acceleration.Register (width_real Geometry size support mem_support)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (attached_linked output_bound)
open Fair (SlotIndex degree)
open Translation.Packet (packets mem_packets outside)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output)
local notation "β" => (width m:ℝ)

variable {v x y : Site} {B R : ℝ} {p : Marked} {T : Finset (Finset Site)}
    {U : ℕ → Finset Site} {L : Finset SlotIndex}

open Translation.Reversal.Direct (domain domain_zero)

theorem domain_radius (m N : ℕ) :
    (Joining.Experiment.reach m N 1 : ℝ) ≤ (width m:ℝ)^N*2 := by
  have h := Acceleration.Order.width_reach m N 1
  rw [show width 1 = 3 from rfl,
    show width (Joining.Experiment.reach m N 1) = 2*Joining.Experiment.reach m N 1+1 from rfl] at h
  exact_mod_cast (show Joining.Experiment.reach m N 1 ≤ width m ^ N * 2 by omega)

theorem top_radius (h : ∃ x ∈ domain m N 1, ‖x-v‖ ≤ R) :
    Bounded m N v (box 1) (R+3) := by
  obtain ⟨x,hx,he⟩ := h
  rw [domain_zero] at hx
  have hx' := (Critical.mem_box_norm.mp hx).trans (domain_radius m N)
  have hb : 1 ≤ β := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hs : 1 ≤ β^N := one_le_pow₀ hb
  have hv : ‖v‖ ≤ β^N*(R+2) := by
    have hd := norm_sub_le_norm_sub_add_norm_sub v x 0
    rw [sub_zero,sub_zero,norm_sub_rev v x] at hd
    rw [mul_add]
    exact hd.trans (add_le_add
      (he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he) hs)) hx')
  have hw : ‖(step m N).val • embed v‖ ≤ R+2 := by
    rw [norm_smul_of_nonneg (step m N).property.le,embed_norm,step]
    change (β⁻¹)^N * ‖v‖ ≤ R+2
    rw [inv_pow,inv_mul_le_iff₀ (pow_pos (width_real m) N)]
    exact hv
  intro y hy
  have hy' : ‖embed y‖ ≤ 1 := by
    rw [embed_norm]
    simpa using Critical.mem_box_norm.mp hy
  exact (norm_sub_le (embed y) ((step m N).val • embed v)).trans ((add_le_add hy' hw).trans (by linarith))

theorem Delivered.confined (h : Delivered m H (domain m N) N S L)
    (g : Geometry m H r u δ) (hs : Bounded m 0 v S B) (hb : 1 ≤ B)
    (ht : Bounded m N v (box 1) B) :
    Confined m v L (β*(B + degree L*H + 2)) := by
  obtain ⟨M,L,hr,T,hT,rfl⟩ := h
  have he := (hr.confined g hs hb).2
  have hn : (degree L:ℝ)*H ≤ (degree (Fair.append L N T):ℝ)*H :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (by rw [hr.valid.degree_append]; exact Nat.le_add_right ..)) g.positive.le
  refine (he.raise (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hn) le_rfl)
    (width_real m).le)).next ?_
  have hb' : 1 ≤ β := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  intro x hx
  refine (ht x (final_subset hT hx)).trans ((le_mul_of_one_le_left (one_pos.le.trans hb) hb').trans ?_)
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) g.positive.le)).trans
    (le_add_of_nonneg_right zero_le_two)) (width_real m).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
