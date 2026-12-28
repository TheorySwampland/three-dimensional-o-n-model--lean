module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A finite test may use a later sample for the unknown leading
coefficient. Even a sparse sequence of successful prefix lengths
forces convergence of all the original readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Filter
open scoped Topology

def tolerance (m : ℕ) : ℝ := 1/(m+1:ℝ)

theorem tolerance_pos (m : ℕ) : 0 < tolerance m := by unfold tolerance; positivity

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def Supply (q : ℕ → ℝ) (α D : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ m, ∃ J, ∃ᶠ N in atTop, ∃ l ≥ N, Weak q (q l) α D c (tolerance m) J N

variable {q : ℕ → ℝ} {p α D c ε : ℝ} {J N : ℕ}

theorem Weak.prune (h : Weak q p α D c ε J N) {M : ℕ} (hm : M ≤ N) :
    Weak q p α D c ε J M :=
  ⟨h.1, (monotone _ 0 0 hm).trans h.2.1, fun i hi =>
    h.2.2 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hm⟩)⟩

theorem Weak.estimate (h : Weak q p α D c ε J N) {k : ℕ} (hk : k ≤ N) :
    dist (q k) p ≤ weight (4*α) k * (D+ε) := by
  have hu := (variation_point _ hk).trans h.2.1
  rw [fit,abs_div,abs_of_pos (weight_pos _ _)] at hu
  rw [Real.dist_eq]
  exact (div_le_iff₀' (weight_pos _ _)).mp hu

theorem Supply.limit (h : Supply q α D) (hα : 0 < α) :
    Tendsto q atTop (𝓝 (limUnder atTop q)) := by
  obtain ⟨_,_,he⟩ := h
  obtain ⟨J,hf⟩ := he 0
  have ht : Tendsto (fun k => weight (4*α) k * (D + tolerance 0)) atTop (𝓝 0) := by
    have hs := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2))).mul_const (D + tolerance 0)
    rw [zero_mul] at hs
    exact hs
  have hc : CauchySeq q := by
    refine Metric.cauchySeq_iff.mpr fun δ hδ => ?_
    obtain ⟨K,hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hδ)))
    refine ⟨K,fun i hi j hj => ?_⟩
    obtain ⟨n,⟨l,_,hu⟩,hn⟩ := (hf.and_eventually (eventually_ge_atTop (max i j))).exists
    exact (dist_triangle_right _ _ (q l)).trans_lt
      ((add_lt_add ((hu.estimate ((le_max_left i j).trans hn)).trans_lt (hK i hi))
        ((hu.estimate ((le_max_right i j).trans hn)).trans_lt (hK j hj))).trans_eq (add_halves δ))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rwa [hx.limUnder_eq]

private theorem often (h : ∃ᶠ N in atTop, ∃ l ≥ N, Weak q (q l) α D c ε J N) (k : ℕ) :
    ∃ᶠ l in atTop, Weak q (q l) α D c ε J k := by
  refine frequently_atTop.mpr fun M => ?_
  obtain ⟨n,⟨l,hl,hw⟩,hn⟩ := (h.and_eventually (eventually_ge_atTop (max M k))).exists
  exact ⟨l,((le_max_left _ _).trans hn).trans hl,hw.prune ((le_max_right _ _).trans hn)⟩

theorem Supply.regular (h : Supply q α D) (hα : 0 < α) :
    0 < limUnder atTop q ∧ Regular (fit q α (limUnder atTop q)) D := by
  have hp := h.limit hα
  have hq (k : ℕ) : Tendsto (fun _ : ℕ => q k) atTop (𝓝 (q k)) := tendsto_const_nhds
  obtain ⟨c,hc,he⟩ := h
  refine ⟨hc.trans_le ?_,?_,?_⟩
  · obtain ⟨_,hw⟩ := he 0
    exact ge_of_tendsto_of_frequently hp ((often hw 0).mono fun _ hh => hh.1)
  · intro k
    have ht := tolerance_zero.const_add D
    rw [add_zero] at ht
    refine ge_of_tendsto' ht fun m => ?_
    obtain ⟨_,hw⟩ := he m
    exact le_of_tendsto_of_frequently (variation_limit (Q := fun _ => q) hq hp α k 0 0)
      ((often hw k).mono fun _ hh => hh.2.1)
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨m,hm⟩ := (tolerance_zero.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨J,hw⟩ := he m
    filter_upwards [eventually_ge_atTop J] with k hk
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (le_of_tendsto_of_frequently
      (fit_limit (Q := fun _ => q) hq hp α 0 k).abs
      ((often hw k).mono fun _ hh => hh.2.2 k (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩))) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
