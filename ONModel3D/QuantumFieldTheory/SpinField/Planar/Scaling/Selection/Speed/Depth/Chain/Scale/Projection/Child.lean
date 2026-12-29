module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Block (width)

private theorem child_inside (l m : ℕ) (hl : 1 ≤ l) (j : ↥(box m)) :
    StatisticalMechanics.move (Block.center 0 l j.val) (box (l-1)) ⊆ box (combine m l-1) := by
  let c := Block.center 0 l j.val
  have hc : ‖c‖ = (width l : ℝ) * ‖j.val‖ := by
    have hh := Block.center_dist 0 l j.val 0
    rw [show Block.center 0 l 0 = 0 by simp [Block.center], dist_zero_right, sub_zero] at hh
    exact hh
  have hcm : ‖c‖ ≤ (width l : ℝ) * m := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (mem_box_norm.mp j.property) (Nat.cast_nonneg _)
  have hwidth : combine m l-1 = m*width l+(l-1) := by
    unfold combine
    omega
  intro x hx
  have hm : ‖x-c‖ ≤ ((l-1 : ℕ) : ℝ) := (Block.mem_move_box c x (l-1)).mp hx
  apply mem_box_norm.mpr
  calc
    _ ≤ ‖x-c‖ + ‖c‖ := norm_le_norm_sub_add x c
    _ ≤ ((l-1 : ℕ) : ℝ) + (width l : ℝ) * m := add_le_add hm hcm
    _ = _ := by rw [hwidth, Nat.cast_add, Nat.cast_mul, mul_comm (m : ℝ), add_comm]

private theorem outside_mul {D : Finset Site} {F A : Observable}
    (hf : Measurable F) (ha : Measurable A) (hs : DependsOn A (D : Set Site)ᶜ) :
    gibbsAverage D (F*A) = gibbsAverage D F * A := by
  funext σ
  have he (η : Pattern 2 D) : A (fillRegion D σ η) = A σ := by
    apply hs
    intro x hx
    have hn : x ∉ D := hx
    simp only [fillRegion, dite_eq_right hn]
  simp only [gibbsAverage_finite (hf.mul ha), gibbsAverage_finite hf,
    ← integral_patternLaw, Pi.mul_apply, he, integral_mul_const]

/-- Averaging over the strict parent interior permits a prior update of
one child interior. A factor measured outside that child tile survives. -/
theorem child (l m : ℕ) (hl : 1 ≤ l) (j : ↥(box m)) {X A : Observable}
    (hx : Continuous X) (ha : Continuous A)
    (hs : DependsOn A ((Block.tile 0 l j.val : Set Site)ᶜ)) :
    gibbsAverage (box (combine m l-1))
      ((X ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * A) =
    gibbsAverage (box (combine m l-1))
      (((gibbsAverage (box (l-1)) X) ∘ StatisticalMechanics.shift (Block.center 0 l j.val)) * A) := by
  let c := Block.center 0 l j.val
  let D := StatisticalMechanics.move c (box (l-1))
  let P := box (combine m l-1)
  let F := X ∘ StatisticalMechanics.shift c
  have hf : Continuous F := hx.comp (continuous_shift c)
  have hd : D ⊆ P := child_inside l m hl j
  have ht : D ⊆ Block.tile 0 l j.val :=
    Finset.map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le _ _))
  have he : DependsOn A (D : Set Site)ᶜ :=
    hs.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr ht))
  calc
    _ = gibbsAverage P (gibbsAverage D (F*A)) :=
      (gibbsAverage_tower hd (.of_continuous (hf.mul ha))).symm
    _ = gibbsAverage P (gibbsAverage D F * A) :=
      congrArg (gibbsAverage P) (outside_mul hf.measurable ha.measurable he)
    _ = _ := by rw [gibbsAverage_shift hx.measurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
