module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Coordinate
import Mathlib.Tactic.FieldSimp

/-! # Moving a field reading along the odd lattice
The point of a fine site is the parent center plus its own offset.
Dilation moves the translation center together with the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory QFTInfra.Foundation Critical Stress
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Match.Stair (point)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped ENNReal Classical

def tiled (R : ℕ) (Y : Field 2 → ℝ) (ω : Field 2) :=
  ∑ i : ↥(box R), Y (move (point R i.val) ω)

theorem point_child (m R : ℕ) (k d : Site) :
    (width m:ℝ) • point (Tree.combine m R) (width R • k + d) = point R d + embed k := by
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hR : 0 < (width R:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [point,point,Tree.width_combine,Nat.cast_mul,map_add,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_add,smul_smul,add_comm]
  congr 1
  · congr 1
    field_simp
  · rw [show (width m:ℝ) * ((width R:ℝ) * width m)⁻¹ * width R = 1 by field_simp,one_smul]

theorem block_tiled (Δ : ℝ) (m R : ℕ) (Y : Field 2 → ℝ) :
    blockField Δ m (tiled R Y) = tiled (Tree.combine m R) (Y ∘ Sensor.D Δ m) := by
  funext ω
  unfold blockField tiled
  refine (Fintype.sum_prod_type (fun p : ↥(box m) × ↥(box R) =>
    Y (move (point R p.2.val) (child Δ m ω p.1.val)))).symm.trans ?_
  refine Fintype.sum_equiv (Tree.grid m R) _ _ fun p => ?_
  change Y (move (point R p.2.val) (move (embed p.1.val) (Sensor.D Δ m ω))) =
    Y (Sensor.D Δ m (move (point (Tree.combine m R) (width R • p.1.val + p.2.val)) ω))
  rw [D_move,point_child,move_add]

variable {μ : FieldLaw 2} {Δ : ℝ} {Y : Field 2 → ℝ} {p : ℕ}

theorem tiled_mem (hμ : ConformalLaw μ Δ) (R : ℕ) (hY : MemLp Y p μ.toMeasure) :
    MemLp (tiled R Y) p μ.toMeasure :=
  memLp_finsetSum Finset.univ (f := fun i : ↥(box R) => Y ∘ move (point R i.val)) fun i _ =>
    hY.comp_measurePreserving (move_preserving hμ (point R i.val))

theorem tiled_bound (hμ : ConformalLaw μ Δ) (R : ℕ)
    (hY : MemLp Y p μ.toMeasure) (hp : 1 ≤ p) :
    lpNorm (tiled R Y) p μ.toMeasure ≤ (width R:ℝ)^3 * lpNorm Y p μ.toMeasure := by
  let F (i : ↥(box R)) := Y ∘ move (point R i.val)
  have hf (i) : MemLp (F i) p μ.toMeasure :=
    hY.comp_measurePreserving (move_preserving hμ _)
  have he (i) : lpNorm (F i) p μ.toMeasure = lpNorm Y p μ.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving hY.aestronglyMeasurable (move_preserving hμ _))
  have H : tiled R Y = ∑ i, F i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [H]
  refine (lpNorm_sum_le (fun i _ => hf i) (show (1:ℝ≥0∞) ≤ p by exact_mod_cast hp)).trans_eq ?_
  rw [Finset.sum_congr rfl (fun i _ => he i),Finset.sum_const,Finset.card_univ,
    Fintype.card_coe,box_card,nsmul_eq_mul,Nat.cast_pow]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
