module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Uniform testing of a compact image by integrable readings

Use finitely many bounded simple readings to approximate the image of
the closed unit ball in L². The approximation tolerance is paid in
the Hilbert norm, while the finite part only uses the first moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open MeasureTheory Filter Set
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem simple_bound (g : Lp.simpleFunc ℝ 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Lp ℝ 2 μ, |⟪u,(g : Lp ℝ 2 μ)⟫| ≤ C * ∫ ω, |u ω| ∂μ := by
  let s := Lp.simpleFunc.toSimpleFunc g
  let C := ∑ x ∈ s.range, |x|
  refine ⟨C,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro u
  rw [L2.inner_def, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (L2.integrable_inner ..).norm
       (((Lp.memLp u).integrable (by norm_num)).abs.const_mul C) ?_)
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun g] with ω hω
  rw [Real.inner_apply,Real.norm_eq_abs,abs_mul,← hω,mul_comm]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun x => |x|)
    (fun _ _ => abs_nonneg _) (s.mem_range_self ω)) (abs_nonneg _)

private theorem compact_unit {K : Set (Lp ℝ 2 μ)} (hK : IsCompact K) {ε : ℝ}
    (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ u : Lp ℝ 2 μ,
      |⟪u,y⟫| ≤ ε * ‖u‖ + C * ∫ ω, |u ω| ∂μ := by
  classical
  let B := fun g : Lp.simpleFunc ℝ 2 μ => Metric.ball (g : Lp ℝ 2 μ) ε
  have hc : K ⊆ ⋃ g, B g := by
    intro y _
    obtain ⟨g,hg⟩ := (Lp.simpleFunc.denseRange (by norm_num : (2:ENNReal) ≠ ⊤)
      (μ := μ)).exists_dist_lt y he
    exact mem_iUnion.mpr ⟨g,hg⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hc
  choose C hC hfinal using (simple_bound (μ := μ))
  refine ⟨∑ g ∈ s, C g, Finset.sum_nonneg (fun g _ => hC g),?_⟩
  intro y hy u
  obtain ⟨g,hg,hd⟩ := mem_iUnion₂.mp (hs hy)
  have hε := mem_ball_iff_norm.mp hd
  have hv : |⟪u,(g : Lp ℝ 2 μ)⟫| ≤ (∑ g ∈ s, C g) * ∫ ω, |u ω| ∂μ :=
    (hfinal g u).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := C) (fun i _ => hC i) hg)
      (integral_nonneg fun _ => abs_nonneg _))
  have ha := abs_add_le ⟪u,y-(g : Lp ℝ 2 μ)⟫ ⟪u,(g : Lp ℝ 2 μ)⟫
  rw [inner_sub_right,sub_add_cancel,← inner_sub_right] at ha
  refine ha.trans (add_le_add ((abs_real_inner_le_norm ..).trans ?_) hv)
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hε.le (norm_nonneg _)

/-- For each tolerance one price works for all pairs, including the
zero vector in the domain. -/
theorem compact_pair {T : E →L[ℝ] Lp ℝ 2 μ}
    (hT : IsCompactOperator T) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp ℝ 2 μ) (v : E), |⟪u,T v⟫| ≤
      ε * ‖u‖ * ‖v‖ + C * (∫ ω, |u ω| ∂μ) * ‖v‖ := by
  obtain ⟨K,hK,hi⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨C,hC,hw⟩ := compact_unit hK he
  refine ⟨C,hC,?_⟩
  intro u v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hm : (‖v‖:ℝ)⁻¹ • v ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hu := hw _ (hi ⟨_,hm,rfl⟩) u
  rw [map_smul,real_inner_smul_right, abs_mul,abs_of_pos (inv_pos.mpr hn),
    ← div_eq_inv_mul,div_le_iff₀ hn,add_mul] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
