module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Size

/-! The full descendant cube at a fixed multiple of the depth grows, with an exponential bound on its volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Acceleration.Order (width_reach)

variable {m q : ℕ}

theorem reach_grows (hm : 0 < m) (k : ℕ) (j : ℕ) : j ≤ reach m j k := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [Layout.reach_succ,combine]
    exact Nat.add_le_add (ih.trans (Nat.le_mul_of_pos_right _ (width_pos m))) hm

theorem reach_tendsto (hm : 0 < m) (hq : 0 < q) (k : ℕ) :
    Tendsto (fun n => reach m (q*n) k) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_left n hq).trans
    (reach_grows hm k _)) tendsto_id

theorem reach_bound (m q k n : ℕ) :
    (reach m (q*n) k:ℝ) ≤ (width k:ℝ) * ((width m:ℝ)^q)^n := by
  have hu : reach m (q*n) k ≤ width (reach m (q*n) k) := by unfold width; omega
  rw [width_reach,pow_mul,mul_comm _ (width k)] at hu
  exact_mod_cast hu

theorem reach_volume (m q k : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ((box (reach m (q*n) k)).card:ℝ) + 1 ≤ B^n := by
  have hm : 1 ≤ (width m:ℝ) := by exact_mod_cast width_pos m
  exact Translation.size_of_box (r := fun n => reach m (q*n) k)
    (one_le_pow₀ hm (n := q)) (Nat.cast_nonneg (width k))
    (.of_forall fun n => ⟨Finset.Subset.refl _,reach_bound m q k n⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
