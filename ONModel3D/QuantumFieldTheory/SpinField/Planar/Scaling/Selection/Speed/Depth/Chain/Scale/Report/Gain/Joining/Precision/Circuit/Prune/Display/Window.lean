module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale

/-! Use a single period-lattice contraction for the entire terminal support, independent of every input or label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act compose)
open Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Letter.Period.Magnetic.Recovery.Seed (act_compose)
open Report (tile tile_zero)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Circuit.Action (Port moved)
open Exterior (Reading)
open scoped Classical

variable {κ ι α : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B : Finset Site} {w : ℝ}
    (g : Cluster.Scheme F u r H δ m n) {η θ : Wide}
    {D : ι → Route} {G : Finset ι}
local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1200000
open Placement (Layout)
variable (l : Parent.Length F u r δ) {L : ℕ} {s : Spacing}

structure Window (F : Frame κ) (v r w : ℝ) (B : Finset Site) (s : Spacing) : Prop where
  period : ∃ i : ℤ, s.val = F.period^i
  small : s.val ≤ 1
  inside : ∀ i ∈ B, s.val * (‖r • embed i‖ + v) ≤ w

theorem Window.fit (F : Frame κ) (B : Finset Site) (v r : ℝ) (hw : 0 < w) :
    ∃ s, Window F v r w B s := by
  let d := (∑ i ∈ B, ‖r • embed i‖) + v
  have hp := inv_pos.mpr F.period_pos
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (inv_lt_one_of_one_lt₀ F.period_gt)
  have ht := hz.mul_const d
  rw [zero_mul] at ht
  obtain ⟨n,hn,h₁⟩ := ((ht.eventually_le_const hw).and (hz.eventually_le_const zero_lt_one)).exists
  refine ⟨⟨_,pow_pos hp n⟩,⟨-(n:ℤ),?_⟩,h₁,fun i hi => ?_⟩
  · change (F.period⁻¹)^n = _
    rw [zpow_neg,zpow_natCast,inv_pow]
  refine le_trans ?_ hn
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (single_le_sum (f := fun i => ‖r • embed i‖) (fun _ _ => norm_nonneg _) hi) _)
    (pow_pos hp _).le

include l in
theorem period (k : ℕ) : ∃ i : ℤ, (spacing g k).val = F.period^i := by
  obtain ⟨p,hp⟩ := l.lattice
  obtain ⟨q,hq⟩ := g.period
  refine ⟨p + q*(k:ℤ),?_⟩
  change r * ((width m:ℝ)⁻¹)^k = _
  rw [hp,hq,zpow_add₀ F.period_pos.ne',zpow_mul,zpow_natCast]

include l in
theorem scale_le (k : ℕ) : (spacing g k).val ≤ 1 := by
  have he : 1 ≤ (width m:ℝ) := by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  exact (mul_le_of_le_one_left (step m k).property.le l.small).trans
    (pow_le_one₀ (inv_nonneg.mpr (Register.width_real m).le) (inv_le_one_of_one_le₀ he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display
end
