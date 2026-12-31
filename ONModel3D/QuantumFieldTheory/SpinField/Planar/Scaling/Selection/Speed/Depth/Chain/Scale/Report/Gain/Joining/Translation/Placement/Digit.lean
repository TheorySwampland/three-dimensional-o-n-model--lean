module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
import Mathlib.Tactic.Linarith

/-! Pull the entire compact test record through a single child cell, using the indicated field normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

def digitTest (m : ℕ) (d : ↥(box m)) (i : Index) :=
  Dilation.pull (wide m) (Reference.translate d.val i.val)

theorem digit_zero (m : ℕ) (d : ↥(box m)) (i : Index) :
    ∀ x ∉ core (1/2), digitTest m d i x = 0 := by
  intro x hx
  change i.val ((width m:ℝ) • x - embed d.val) = 0
  apply i.property.2
  change ¬ ‖(width m:ℝ) • x - embed d.val‖ ≤ 1/2
  have hb := norm_le_norm_sub_add ((width m:ℝ) • x) (embed d.val)
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),embed_norm] at hb
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge (show ¬ ‖x‖ ≤ 1/2 from hx))
    (Nat.cast_pos.mpr (width_pos m) : 0 < (width m:ℝ))
  have hd := Critical.mem_box_norm.mp d.property
  unfold width at ht hb ⊢
  push_cast at ht hb ⊢
  linarith

def digit (m : ℕ) (d : ↥(box m)) (i : Index) : Index :=
  ⟨digitTest m d i,by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2)) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => hx (digit_zero m d i x h.not_ge),
    digit_zero m d i⟩

def factor (Δ : ℝ) (m : ℕ) := (width m:ℝ)^3 / (width m:ℝ)^Δ

def descend (Δ : ℝ) (m : ℕ) (d : ↥(box m)) (x : Index → ℝ) (i : Index) :=
  factor Δ m * x (digit m d i)

theorem descend_values (Δ : ℝ) (m : ℕ) (d : ↥(box m)) (ω : Field 2) :
    descend Δ m d (values tests ω) = values tests ((D Δ m ω).comp (Reference.translate d.val)) :=
  rfl

theorem descend_continuous (Δ : ℝ) (m : ℕ) (d : ↥(box m)) : Continuous (descend Δ m d) :=
  continuous_pi fun _ => continuous_const.mul (continuous_apply _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
