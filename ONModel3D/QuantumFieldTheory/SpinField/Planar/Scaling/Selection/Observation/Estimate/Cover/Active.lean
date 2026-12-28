module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Table
import Mathlib.Tactic.Linarith

/-! A physical radius for the flat regions of a separated test can be
chosen once for all lattice spacings. The same radius bounds the
reciprocals of the sizes of the sampling region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical MeasureTheory Filter QFTInfra.Foundation
open Tail (points mem_points)

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

def FixedRadius (ν : Law) (i : Separate.Test) (h : ℝ) : Prop :=
  ∀ a : Spacing, ∀ x ∈ points ν a i,
    (∀ j k, j ≠ k → 8*h < a.val * dist (x j) (x k)) ∧
    ∀ j, a.val * ‖x j‖ ≤ 1/h

theorem fixed_radius (ν : Law) (i : Separate.Test) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ FixedRadius ν i h := by
  obtain ⟨K,hK,hj,ha⟩ := Lattice.compact_active i
  have hmem (a : Spacing) (x) (hx : x ∈ points ν a i) : jointPoint a x ∈ K := by
    apply ha a x
    intro j
    left
    intro hz
    apply mem_points.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (show sampleCoeff ν a (i.f j) (x j) = 0
      by rw [sampleCoeff,hz,mul_zero])
  by_cases hn : K.Nonempty
  case neg =>
    exact ⟨1,zero_lt_one,le_rfl,fun a x hx => (hn ⟨_,hmem a x hx⟩).elim⟩
  have hd : ∀ᶠ t : ℝ in atTop, ∀ j k, j ≠ k → ∀ y ∈ K,
      8/t < dist (y j) (y k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases he : j = k
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hc : Continuous (fun y : Config 2 i.n => dist (y j) (y k)) :=
      (continuous_apply j).dist (continuous_apply k)
    obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn hn hc.continuousOn
    have hp : 0 < dist (y j) (y k) := dist_pos.mpr (fun h => he (hj y hy h))
    filter_upwards [eventually_gt_atTop (8/dist (y j) (y k)),eventually_gt_atTop (0:ℝ)]
      with t ht ht' _ z hz
    exact ((div_lt_iff₀' ht').mpr ((div_lt_iff₀ hp).mp ht)).trans_le (hm hz)
  have hc : ∀ᶠ t : ℝ in atTop, ∀ j, ∀ y ∈ K, ‖y j‖ ≤ t := by
    refine eventually_all.mpr fun j => ?_
    have ht : Continuous (fun y : Config 2 i.n => ‖y j‖) := (continuous_apply j).norm
    obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn hn ht.continuousOn
    filter_upwards [eventually_ge_atTop ‖y j‖] with t ht' z hz
    exact (hm hz).trans ht'
  obtain ⟨t,ht,hs,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and (hd.and hc)).exists
  have ht' := zero_lt_one.trans_le ht
  refine ⟨1/t,one_div_pos.mpr ht',(div_le_one ht').mpr ht,fun a x hx => ?_⟩
  have h := hmem a x hx
  constructor
  · intro j k hjk
    have h' := hs j k hjk _ h
    dsimp only [jointPoint] at h'
    rw [dist_sample_site] at h'
    rw [← mul_div_assoc,mul_one]
    exact h'
  · intro j
    have h' := hu j _ h
    dsimp only [jointPoint] at h'
    rw [norm_sample_site] at h'
    rwa [one_div,one_div,inv_inv]

variable {ν : Law} {i : Separate.Test} {a : Spacing} {s h : ℝ} {m : ℕ}

theorem Sizes.points (u : Sizes a s h m) (hi : FixedRadius ν i h) :
    ∀ x ∈ Tail.points ν a i, Layout m (wordRadius a h) (horizon a s) x := by
  intro x hx
  obtain ⟨hd,hc⟩ := hi a x hx
  refine u.word (fun j => (hc j).trans_lt ?_) hd
  exact (one_div_le_one_div_of_le u.positive u.fixed).trans_lt
    (div_lt_div_of_pos_right (by norm_num) u.positive)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
