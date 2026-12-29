module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Redraw.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Marginal
import Mathlib.Tactic.Ring

/-! Testing the label posterior against the opposite side of the conditional product law. -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open MeasureTheory Finset
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Hole
open Hole.Assembly (divide divide_rest divide_hole)

local notation "Pat" => UniqueCFT.Entropy.Pattern
local notation "weight" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {D X Y : Finset α}
  {I : Type} [DecidableEq I]

private theorem integrate_side (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D)
    (hY : Y ⊆ D) (hd : Disjoint X Y) (G : Pat (D \ X) → ℝ) :
    ∃ K : Pat (D \ (X ∪ Y)) → ℝ, ∀ F : Pat (D \ Y) → ℝ,
      (∑ w : Pat D, Law.splitWeight μ X Y w * (F (rest Y w) * G (rest X w))) =
        ∑ w : Pat D, weight μ w * (F (rest Y w) * K (rest (X ∪ Y) w)) := by
  have hYX : Y ⊆ D \ X :=
    fun _ hy => mem_sdiff.mpr ⟨hY hy, fun hx => disjoint_left.mp hd hx hy⟩
  have hu : D \ (X ∪ Y) ∪ Y = D \ X := by
    simpa only [Finset.sdiff_sdiff_left', sdiff_union_distrib] using sdiff_union_of_subset hYX
  have hs : Disjoint (D \ (X ∪ Y)) Y :=
    disjoint_left.mpr fun _ hz hy => (mem_sdiff.mp hz).2 (mem_union_right _ hy)
  let e := UniqueCFT.Entropy.split hs hu
  let hZY : D \ (X ∪ Y) ⊆ D \ Y := sdiff_subset_sdiff_right D subset_union_right
  have hrest (w : Pat D) :
      rest (X ∪ Y) w = restrictBits hZY (rest Y w) := rfl
  have hside (u : Pat (D \ Y)) (v : Pat Y) :
      rest X ((divide hY).symm (u,v)) = e.symm (restrictBits hZY u,v) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change (rest (X ∪ Y) ((divide hY).symm (u,v)), restrictBits hY ((divide hY).symm (u,v))) = _
    rw [hrest, divide_rest, divide_hole]
  let K (z : Pat (D \ (X ∪ Y))) := ∑ y : Pat Y, Entropy.conditional μ z y * G (e.symm (z,y))
  refine ⟨K, fun F => ?_⟩
  have hq (w : Pat D) : Law.splitWeight μ X Y w =
      weight μ (rest Y w) * Entropy.conditional μ (rest (X ∪ Y) w) (restrictBits hY w) := by
    rw [Law.splitWeight_symm μ X Y, Law.splitWeight_factor μ hY hX hd.symm]
    change _ * Entropy.conditional μ (rest (Y ∪ X) w) _ = _
    rw [union_comm Y X]
  calc
    _ = ∑ w : Pat D, weight μ (rest Y w) *
        Entropy.conditional μ (rest (X ∪ Y) w) (restrictBits hY w) *
        (F (rest Y w) * G (rest X w)) := by simp only [hq]
    _ = ∑ u : Pat (D \ Y), weight μ u * (F u * K (restrictBits hZY u)) := by
      rw [← (divide hY).symm.sum_comp, Fintype.sum_prod_type]
      simp only [divide_rest, divide_hole, hrest, hside, K, mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by
      have he := Entropy.sum_weight_mul_restrict μ (sdiff_subset : D \ Y ⊆ D)
        (fun u => F u * K (restrictBits hZY u))
      exact he.symm

/-- Under the conditional product law, the label of one side can be
replaced by its posterior on the common digits when tested on the other side. -/
theorem split_posterior_test (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hY : Y ⊆ D)
    (hd : Disjoint X Y) (f : Pat D → I)
    (hf : ∀ w v, rest Y w = rest Y v → f w = f v) (i : I) (k : Pat (D \ X) → ℝ) :
    (∑ w : Pat D, Law.splitWeight μ X Y w * ((if f w = i then (1 : ℝ) else 0) * k (rest X w))) =
      ∑ w : Pat D, Law.splitWeight μ X Y w *
        (posterior μ (union_subset hX hY) f i w * k (rest X w)) := by
  let hXY := union_subset hX hY
  let F (u : Pat (D \ Y)) : ℝ := if f ((divide hY).symm (u,fun _ => false)) = i then 1 else 0
  have hF (w : Pat D) : F (rest Y w) = if f w = i then 1 else 0 := by
    dsimp only [F]
    rw [hf _ w (divide_rest hY _ _)]
  let F' (u : Pat (D \ Y)) :=
    Forecast.forecast μ hXY (fun v => if f v = i then (1 : ℝ) else 0)
      (restrictBits (sdiff_subset_sdiff_right D subset_union_right) u)
  have hF' (w : Pat D) : F' (rest Y w) = posterior μ hXY f i w := rfl
  obtain ⟨K, hK⟩ := integrate_side μ hX hY hd k
  calc
    _ = ∑ w : Pat D, weight μ w * ((if f w = i then (1 : ℝ) else 0) * K (rest (X ∪ Y) w)) := by
      simpa only [hF] using hK F
    _ = ∑ w : Pat D, weight μ w * (posterior μ hXY f i w * K (rest (X ∪ Y) w)) :=
      (posterior_test μ hXY f i K).symm
    _ = _ := by simpa only [hF'] using (hK F').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
