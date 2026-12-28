module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Word

/-! # The same affine slope after combining common and relative displacements -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}

open Discrete.Cover (pair_distance)

theorem pair_value {x : Fin 2 → Site} (a : Spacing) (p : Layout m H M x) (ho : 8*R ≤ M)
    (hp : H ≤ ⌊dist (x 1) (x 0)/8⌋₊) (hd : dist (x 1) (x 0) ≤ (R:ℝ)/2)
    {k : Fin 2} (hy : y - x k ∈ box H) (i j : Fin 3) :
    pairPotential a R H x i j y =
      a.val * (x 0 i:ℝ) / 4 * ((x k j:ℝ) - x 0 j) +
      a.val * (x k i:ℝ) / 4 * ((y j:ℝ) - x k j) := by
  have hu : (H:ℝ) ≤ dist (x 1) (x 0)/8 :=
    (Nat.cast_le.mpr hp).trans (Nat.floor_le (by positivity))
  have ha : y-x 0 ∈ box R := by
    have h := (norm_add_le (y-x k) (x k-x 0)).trans
      (add_le_add (mem_box_norm.mp hy) (pair_distance x k))
    rw [sub_add_sub_cancel] at h
    have hx : 0 ≤ dist (x 1) (x 0) := dist_nonneg
    exact mem_box_norm.mpr (h.trans (by linarith only [hu,hd,hx]))
  have hb : y-x 0-(x k-x 0) ∈ box H := by rw [sub_sub_sub_cancel_right]; exact hy
  rw [pairPotential,ite_eq_left hd]
  change potential a R (x 0) i j y + word a H (fun k => x k-x 0) i j (y-x 0) = _
  rw [potential_eq a ha,word_eq a (p.relative ho hd) hb]
  simp only [Pi.sub_apply,Int.cast_sub]
  ring

theorem pair_affine {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (k : Fin 2) :
    Affine a (pairRadius a h x) (x k) (jointPotential a h x) := by
  let H := pairRadius a h x
  let R := wordRadius a h
  by_cases hd : dist (x 1) (x 0) ≤ (R:ℝ)/2
  · have hp : H ≤ ⌊dist (x 1) (x 0)/8⌋₊ := min_le_right ..
    have hz : x k - x k ∈ box H := by rw [sub_self]; exact origin_mem _
    intro i j y hy
    rw [jointPotential,pair_value a p ho hp hd hy,pair_value a p ho hp hd hz,
      sub_self,mul_zero,add_zero]
  have he : jointPotential a h x = word a H x := by
    unfold jointPotential pairPotential
    rw [ite_eq_right hd]
    rfl
  rw [he]
  exact word_affine a p k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
