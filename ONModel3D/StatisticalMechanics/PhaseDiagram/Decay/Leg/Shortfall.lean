module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Positive.Lower

/-! The normalized three-point function is close to `2 α / (|u| |v|)` at almost all pairs
of points, so its shortfall below a fixed positive number vanishes in the mean. This is used
for the second arm mass in reconnect/backward.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open Filter MeasureTheory Metric Set
open Tensor (corner)
open Threshold (BoundaryState)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Chain (mean Positive Null Expansion Regular)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The shortfall of the normalized three-point function below `κ`. -/
def shortfall (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (κ : ℝ) (R : ℕ)
    (u v : Site) : ℝ :=
  max 0 (κ - mean i j ν R [.site true u,.site true v,.pole false 0])

/-- The shortfall vanishes in the mean over a large box. -/
theorem shortfall_small (h : BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hn : Null i j ν) (he : Expansion i j ν) (hp : Positive i j ν) (L : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ R : ℕ in atTop,
      ∑ p ∈ box (L * R) ×ˢ box (L * R), shortfall i j ν κ R p.1 p.2 ≤ η * (R:ℝ)^6 := by
  obtain ⟨a,b,ha,hc⟩ := hp
  let K : ℝ := 2 * L + 2
  have hK : 0 < K := by positivity
  let κ := a / K ^ 2
  have hκ : 0 < κ := by positivity
  refine ⟨κ,hκ,fun η hη => ?_⟩
  let F (R : ℕ) (u v : Site) : ℝ :=
    if u ∈ box (L * R) ∧ v ∈ box (L * R) then shortfall i j ν κ R u v else 0
  let f (R : ℕ) (q : Space × Space) : ℝ := F R (corner R q.1) (corner R q.2)
  let μ := (volume : Measure Space).prod (volume : Measure Space)
  let T := closedBall (0 : Space) K ×ˢ closedBall (0 : Space) K
  have hT : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF (R : ℕ) (u v : Site) : 0 ≤ F R u v ∧ F R u v ≤ κ := by
    simp only [F]
    split_ifs
    · refine ⟨le_max_left _ _,max_le hκ.le ?_⟩
      linarith [Chain.mean_triple_nonneg h hij R 0 u v]
    · exact ⟨le_rfl,hκ.le⟩
  have hmem {R : ℕ} (hR : 1 ≤ R) {x : Space} (hx : corner R x ∈ box (L * R)) :
      x ∈ closedBall (0 : Space) K := by
    rw [mem_closedBall_zero_iff]
    have h2 := Tensor.norm_corner_le hR x
    have h3 := Tensor.norm_point_le hR hx
    have h4 : (2:ℝ) / R ≤ 2 := div_le_self two_pos.le (by exact_mod_cast hR)
    have h5 := norm_sub_norm_le x (Tensor.point R (corner R x))
    rw [norm_sub_rev] at h5
    simp only [K]
    linarith
  have hsup {R : ℕ} (hR : 1 ≤ R) {q : Space × Space} (hq : q ∉ T) : f R q = 0 := by
    simp only [f,F]
    exact ite_eq_right fun h1 => hq ⟨hmem hR h1.1,hmem hR h1.2⟩
  have hm (R : ℕ) : Measurable (f R) :=
    (measurable_of_countable fun p : Site × Site => F R p.1 p.2).comp
      (((Tensor.measurable_corner R).comp measurable_fst).prodMk
        ((Tensor.measurable_corner R).comp measurable_snd))
  have hbound {R : ℕ} (hR : 1 ≤ R) (q : Space × Space) : ‖f R q‖ ≤ T.indicator (fun _ => κ) q := by
    by_cases hq : q ∈ T
    · rw [indicator_of_mem hq,Real.norm_of_nonneg (hF R _ _).1]
      exact (hF R _ _).2
    · rw [indicator_of_notMem hq,hsup hR hq,norm_zero]
  have hdom : Integrable (T.indicator fun _ => κ) μ :=
    (continuous_const.continuousOn.integrableOn_compact hT).integrable_indicator hT.measurableSet
  have hlim : Tendsto (fun R => ∫ q, f R q ∂μ) atTop (𝓝 (∫ _, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun R => (hm R).aestronglyMeasurable)
      ((eventually_ge_atTop 1).mono fun R hR => .of_forall (hbound hR)) hdom ?_
    filter_upwards [Chain.ae_generic] with q hq
    refine tendsto_const_nhds.congr' ?_
    by_cases hqT : q ∈ T
    · have h1 := Chain.triple_point h hij hr hn he (fun a => (hq a).1) (fun a => (hq a).2.1)
        (fun a => (hq a).2.2)
      filter_upwards [hc,h1.eventually (lt_mem_nhds (neg_lt_zero.mpr hκ))] with R hR h2
      have h3 : (K ^ 2)⁻¹ ≤ ‖q.1‖⁻¹ * ‖q.2‖⁻¹ := by
        have pos (x : Space) (hx : ∀ a : Fin 3, x a ≠ 0) : 0 < ‖x‖ :=
          norm_pos_iff.mpr fun h0 => hx 0 (by simp [h0])
        rw [sq,mul_inv]
        exact mul_le_mul
          (inv_anti₀ (pos _ fun a => (hq a).1) (mem_closedBall_zero_iff.mp hqT.1))
          (inv_anti₀ (pos _ fun a => (hq a).2.1) (mem_closedBall_zero_iff.mp hqT.2))
          (by positivity) (by positivity)
      have h4 : 2 * κ ≤ 2 * Chain.coefficient i j ν R * (‖q.1‖⁻¹ * ‖q.2‖⁻¹) := by
        calc _ = 2 * a * (K ^ 2)⁻¹ := by simp only [κ]; ring
          _ ≤ _ := mul_le_mul (by linarith [hR.1]) h3 (by positivity) (by linarith [hR.1])
      have h5 : Chain.read i j ν [.spot true q.1,.spot true q.2,.pole false 0] R =
          mean i j ν R [.site true (corner R q.1),.site true (corner R q.2),.pole false 0] := by
        simp [Chain.read,Chain.Piece.atom,Chain.Atom.site,Chain.corner_zero]
      rw [h5] at h2
      simp only [f,F]
      split_ifs
      · exact (max_eq_left (by linarith)).symm
      · rfl
    · filter_upwards [eventually_ge_atTop 1] with R hR
      exact (hsup hR hqT).symm
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hη),eventually_ge_atTop 1] with R h1 hR
  have h2 := Chain.sum_pair hR (box (L * R)) (F := F R) (fun u hu v => by simp [F,hu])
    (fun u v hv => by simp [F,hv])
    (hdom.mono' (hm R).aestronglyMeasurable (.of_forall (hbound hR)))
  have h3 : ∑ p ∈ box (L * R) ×ˢ box (L * R), shortfall i j ν κ R p.1 p.2 =
      ∑ p ∈ box (L * R) ×ˢ box (L * R), F R p.1 p.2 := Finset.sum_congr rfl fun p hp => by
    simp only [F,ite_eq_left (Finset.mem_product.mp hp)]
  rw [h3,h2,mul_comm]
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
