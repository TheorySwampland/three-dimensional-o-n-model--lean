module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Diagonal

/-! # A change of prediction radius for a local cubic insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Tests} {c : Part}
    {n : ℕ → ℕ} {p u : ℝ} {Z : Local c n}

/-- The insertion and its support are unchanged. The unit in which we
test the power bound changes by a fixed positive factor. -/
theorem zoom (Z : Local c n) (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    ∃ Y : Local c (fun j => ⌊u * n j⌋₊), Y.X = Z.X := by
  refine ⟨⟨Z.X,Z.r,Z.admissible,Z.support,fun L => ?_⟩,rfl⟩
  obtain ⟨K,hK,h⟩ := fraction_covers hn hu
  filter_upwards [h,Z.shrinks (K*L)] with j h₁ h₂
  exact Nat.le_of_mul_le_mul_left ((mul_assoc ..).symm.trans_le (h₂.trans h₁)) hK

theorem zoom_invisible (hn : Tendsto n atTop atTop) (hu : 0 < u) (hu' : u ≤ 1)
    (hi : Z.Invisible ν Q) {Y : Local c (fun j => ⌊u * n j⌋₊)}
    (hY : Y.X = Z.X) : Y.Invisible ν Q := by
  obtain ⟨K,hK,h⟩ := fraction_covers hn hu
  intro m d hd
  rw [hY]
  filter_upwards [h,hi (K*m) d hd] with j h₁ h₂
  refine h₂.rescale hK ?_ h₁
  refine (Nat.cast_le (α := ℝ)).mp ?_
  exact (Nat.floor_le (by positivity)).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hu')

theorem inner_radius (hn : Tendsto n atTop atTop) (hu : 0 < u)
    {r : ℝ} (hr' : r < u) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ j in atTop, ⌊v*r*n j⌋₊ ≤ ⌊v * (⌊u * n j⌋₊ : ℕ)⌋₊ := by
  filter_upwards [(PointSource.fraction_limit hn hu).eventually_const_le hr',
    hn.eventually_gt_atTop 0] with j ht hj
  rw [mesh_val hj,inv_mul_eq_div,le_div_iff₀ (Nat.cast_pos.mpr hj)] at ht
  apply Nat.floor_mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht hv.le

theorem zoom_degree (hn : Tendsto n atTop atTop) (hu : 0 < u)
    (hc : PredictionComparison IsBoundedObservable) (hd : Z.source.Degree p) :
    ∀ {Y : Local c (fun j => ⌊u * n j⌋₊)}, Y.X = Z.X → Y.Degree p := by
  intro Y hY
  obtain ⟨B,R,hB,hR,hb⟩ := hd.power
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hu)
  obtain ⟨D,hD,hcomp⟩ := hc
  refine ⟨D * (B * r^(-p)),by positivity,fun v hv hv' => ?_⟩
  have ht := mul_pos hv hr
  have he : v*r < R := (mul_lt_of_lt_one_left hr hv').trans (lt_min_iff.mp hr').1
  rw [hY]
  filter_upwards [hb _ ht he,Z.support_fraction ht,(fraction_grows hn ht).eventually hcomp,
    inner_radius hn hu (lt_min_iff.mp hr').2 hv] with j hj hs hc' hk
  refine (hc' _ (Z.bounded j) (dependsOn_box_mono hs (Z.support j)) _ hk).trans ?_
  refine (mul_le_mul_of_nonneg_left hj hD.le).trans_eq ?_
  rw [Real.mul_rpow hv.le hr.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
