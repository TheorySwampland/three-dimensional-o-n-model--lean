module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Localize
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A normalized continuous test supported inside a shrinking window
approximates a vector reading at its marked point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial

open Filter MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set Location} {x : Location} {f : Location → E}

private theorem near_point (hs : IsCompact S) (hx : x ∈ interior S) (hf : ContinuousOn f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : Location → ℝ, Continuous κ ∧ tsupport κ ⊆ interior S ∧
      dist (∫ y in S, κ y • f y) (f x) ≤ ε := by
  let U := interior S ∩ interior {y | dist (f y) (f x) < ε}
  have hu : IsOpen U := isOpen_interior.inter isOpen_interior
  have hxu : x ∈ U := ⟨hx,mem_interior_iff_mem_nhds.mpr
    (Metric.tendsto_nhds.mp (hf.continuousAt (mem_interior_iff_mem_nhds.mp hx)).tendsto ε hε)⟩
  have hc : IsCompact (closure U) := hs.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.inter_subset_left.trans interior_subset) hs.isClosed)
  obtain ⟨g,hg,h1,hg'⟩ := exists_tsupport_one_of_isOpen_isClosed hu hc
    (isClosed_singleton (x := x)) (Set.singleton_subset_iff.mpr hxu)
  have ht : tsupport ⇑g ⊆ interior S := hg.trans Set.inter_subset_left
  have hk : HasCompactSupport ⇑g := hs.of_isClosed_subset (isClosed_tsupport _)
    (ht.trans interior_subset)
  have hp : 0 < ∫ y in S, g y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk
        (fun y => (hg' y).1) (x := x) ((h1 (Set.mem_singleton x)).trans_ne one_ne_zero)
    intro y hy
    exact of_not_not fun hn => hy (interior_subset (ht (subset_tsupport _ hn)))
  let κ := fun y => (∫ z in S, g z)⁻¹ * g y
  have hκ : Continuous κ := continuous_const.mul g.continuous
  have hi : IntegrableOn κ S := ContinuousOn.integrableOn_compact hs hκ.continuousOn
  have hm : ∫ y in S, κ y = 1 := by
    unfold κ
    rw [integral_const_mul,inv_mul_cancel₀ hp.ne']
  have hl (y) (hy : κ y ≠ 0) : y ∈ U :=
    hg (subset_tsupport _ (right_ne_zero_of_mul hy))
  have htκ : tsupport κ ⊆ tsupport ⇑g :=
    closure_minimal (fun y hy => subset_tsupport _ (right_ne_zero_of_mul
      (show κ y ≠ 0 from hy))) (isClosed_tsupport _)
  refine ⟨κ,hκ,htκ.trans ht,?_⟩
  have hj : IntegrableOn (fun y => κ y • f y) S :=
    ContinuousOn.integrableOn_compact hs (hκ.continuousOn.smul hf)
  have he : ∫ y in S, κ y • f x = f x := by rw [integral_smul_const,hm,one_smul]
  rw [dist_eq_norm,← he,← integral_sub hj (hi.smul_const _)]
  refine (norm_integral_le_of_norm_le (hi.mul_const ε) (ae_of_all _ fun y => ?_)).trans_eq ?_
  · by_cases hy : κ y = 0
    · simp [hy]
    have hy' : 0 ≤ κ y := mul_nonneg (inv_nonneg.mpr hp.le) (hg' y).1
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hy',← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_of_lt (interior_subset (hl y hy).2)) hy'
  rw [integral_mul_const,hm,one_mul]

theorem approximate (hs : IsCompact S) (hx : x ∈ interior S) (hf : ContinuousOn f S) :
    ∃ κ : ℕ → Location → ℝ, (∀ n, Continuous (κ n)) ∧
      (∀ n, tsupport (κ n) ⊆ interior S) ∧
      Tendsto (fun n => ∫ p in S, κ n p • f p) atTop (𝓝 (f x)) := by
  choose κ hc ht he using fun n : ℕ => near_point hs hx hf
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)
  refine ⟨κ,hc,ht,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) he tendsto_one_div_add_atTop_nhds_zero_nat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial
end
