module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Row

/-!
# Local boundedness and the one-slot limit

No rate of convergence is required when the other slots are fixed.
The first finite expansion already gives the one-slot limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Summation (UnitBand widths widths_pos widths_le)

theorem Rows.box (hr : Rows F K Δ a b C d) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (i : ι) : BoxBound (sampled F a) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  have ha := hr.positive
  have hC := hr.cost
  intro k
  let R := width a k / (2*a)
  have hR : 0 < R := div_pos (width_pos ha _) (by positivity)
  refine ⟨R ^ (-b i) * (C * 2 ^ (k * d)), by positivity, ?_⟩
  intro n hn p
  let w := widths n p.1
  have hw : ∀ j, w j ∈ Set.Icc (width a k) (2*a) :=
    fun j => ⟨widths_lower ha hn p.1 j,widths_le ha n p.1 j⟩
  obtain ⟨u,T,hu,hT,he⟩ := hr.row i w k (fun j _ => hw j) p.2
  have hp : 0 < w i := widths_pos ha n p.1 i
  have he' := he (w i) hp (hw i).2
  rw [Function.update_eq_self] at he'
  change ‖F w p.2‖ ≤ _
  rw [he']
  have ht : UnitRadius (w i / (2*a)) :=
    ⟨div_pos hp hu.positive,(div_le_one hu.positive).mpr (hw i).2⟩
  have h₁ := hu.scale _ ht
  rw [div_mul_cancel₀ _ hu.positive.ne'] at h₁
  have h₂ := Real.rpow_le_rpow_of_nonpos hR
    (div_le_div_of_nonneg_right (hw i).1 hu.positive.le) (neg_nonpos.mpr (hr.weights i))
  have h₃ : ‖u (w i)‖ ≤ R ^ (-b i) * ‖u (2*a)‖ := by
    rw [h₁,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul h₂ (flow_contract hc ho ht _) (norm_nonneg _) (by positivity)
  refine ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg T))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hT (by positivity)

theorem trajectory_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) {e : ℝ} (he : 0 ≤ e)
    {u : ℝ → MagneticSpace K Δ} (hu : Expansion.Propagates (magneticExtension K) Δ e r u) :
    ∃ v, Tendsto u (𝓝[>] 0) (𝓝 v) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  obtain ⟨s,_,hs,hp⟩ := Expansion.finite_powers hc ho e 1 (by linarith)
    (Visible.Volume.finite hν hS h ht _)
  obtain ⟨v,hv⟩ := hp hu
  let P (t : ℝ) := ∑ d ∈ s, t ^ d • v d
  have hP : Continuous P := continuous_finsetSum s fun d hd =>
    (Real.continuous_rpow_const (hs d hd)).smul continuous_const
  have h₀ : Tendsto (fun t : ℝ => (t / r) * ‖u r‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).div_const r).mul_const ‖u r‖)
  have ht' : Tendsto (fun t => u t - P t) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h₀)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hu.positive)] with t ht₁ ht₂
    simpa only [P,Real.rpow_one] using hv t ht₁ ht₂.le
  exact ⟨P 0, by simpa using ht'.add ((hP.tendsto 0).mono_left nhdsWithin_le_nhds)⟩

theorem Rows.single [Fintype ι] (hr : Rows F K Δ a b C d)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (i : ι) (w : ι → ℝ) (hw : ∀ j, 0 < w j ∧ w j ≤ 2*a) (x : X) :
    ∃ v, Tendsto (fun t => F (Function.update w i t) x) (𝓝[>] 0) (𝓝 v) := by
  have hw' : ∀ᶠ N in atTop, ∀ j, width a N < w j :=
    eventually_all.mpr fun j =>
      (tendsto_nhdsWithin_iff.mp (Summation.tendsto_width hr.positive)).1.eventually (eventually_lt_nhds (hw j).1)
  obtain ⟨N,hN⟩ := hw'.exists
  obtain ⟨u,T,hu,_,he⟩ := hr.row i w N (fun j _ => ⟨(hN j).le,(hw j).2⟩) x
  obtain ⟨v,hv⟩ := trajectory_limit hν hS h ht (hr.weights i) hu
  refine ⟨T v,((T.continuous.tendsto v).comp hv).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds hu.positive)] with t ht₁ ht₂
  exact (he t ht₁ ht₂.le).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
