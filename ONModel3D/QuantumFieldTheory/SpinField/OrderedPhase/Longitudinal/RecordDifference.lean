module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OverlapDifference
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The conditional response to a finite record and its change under signal
projection, longitudinal-zero/sparse.md, lines 62–72. The density identity
uses the same reference probability for both signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {I : Type*} [Fintype I] {p a R : ℝ}

theorem continuous_density (a R : ℝ) (ω : I → Record) :
    Continuous (fun u : EuclideanSpace ℝ I => density a R u ω) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have hc : Continuous (fun u : EuclideanSpace ℝ I => a + R * u i) :=
    continuous_const.add (continuous_const.mul (EuclideanSpace.proj i).continuous)
  rcases ω i with _ | (_ | _)
  · exact continuous_const
  · exact (continuous_const.sub hc).div_const _
  · exact hc.div_const _

variable [DecidableEq I] {h : (I → Record) → ℝ}

def response (p a R : ℝ) (h : (I → Record) → ℝ) (u : EuclideanSpace ℝ I) : ℝ :=
  ∑ ω, recordWeight p (fun i => a + R * u i) ω * h ω

theorem continuous_response (p a R : ℝ) (h : (I → Record) → ℝ) :
    Continuous (response p a R h) := by
  refine continuous_finsetSum _ fun ω _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun i _ => ?_
  have hc : Continuous (fun u : EuclideanSpace ℝ I => a + R * u i) :=
    continuous_const.add (continuous_const.mul (EuclideanSpace.proj i).continuous)
  rcases ω i with _ | (_ | _)
  · exact continuous_const
  · exact continuous_const.mul (continuous_const.sub hc)
  · exact continuous_const.mul hc

theorem abs_response_le (hp : p ∈ Set.Icc 0 1) (hh : ∀ ω, |h ω| ≤ 1)
    {u : EuclideanSpace ℝ I} (hu : ∀ i, a + R * u i ∈ Set.Icc 0 1) :
    |response p a R h u| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_recordWeight p (fun i => a + R * u i)).le)
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := recordWeight_nonneg hp hu ω
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (hh ω)

theorem response_sub_eq (ha : a ∈ Set.Ioo 0 1) (p R : ℝ) (h : (I → Record) → ℝ)
    (u v : EuclideanSpace ℝ I) :
    response p a R h u - response p a R h v =
      ∑ ω, recordWeight p (fun _ => a) ω * h ω * (density a R u ω - density a R v ω) := by
  rw [response, response, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← recordWeight_mul_density ha p R u ω, ← recordWeight_mul_density ha p R v ω,
    mul_sub, mul_right_comm _ _ (h ω), mul_right_comm _ _ (h ω)]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) {U : Ω → ℝ} {u v : Ω → EuclideanSpace ℝ I}

private theorem integrable_mul (hU : Integrable U μ) {F : Ω → ℝ} (hF : Continuous F) :
    Integrable (fun x => U x * F x) μ := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact hU.mul_bdd hF.aestronglyMeasurable (ae_of_all _ fun x => hB x (Set.mem_univ x))

theorem integrable_response_difference (hU : Integrable U μ) (hu : Continuous u)
    (hv : Continuous v) (p a R : ℝ) (h : (I → Record) → ℝ) :
    Integrable (fun x => U x * (response p a R h (u x) - response p a R h (v x))) μ :=
  integrable_mul μ hU (((continuous_response p a R h).comp hu).sub
    ((continuous_response p a R h).comp hv))

omit [DecidableEq I] in
theorem integrable_density_difference (hU : Integrable U μ) (hu : Continuous u)
    (hv : Continuous v) (a R : ℝ) (ω : I → Record) :
    Integrable (fun x => U x * (density a R (u x) ω - density a R (v x) ω)) μ :=
  integrable_mul μ hU (((continuous_density a R ω).comp hu).sub
    ((continuous_density a R ω).comp hv))

theorem integrable_response_overlap (hU : Integrable U μ) (hu : Continuous u)
    (hv : Continuous v) (p a R : ℝ) :
    Integrable (fun z => U z.1 * U z.2 * (∑ ω, recordWeight p (fun _ => a) ω *
      (density a R (u z.1) ω - density a R (v z.1) ω) *
      (density a R (u z.2) ω - density a R (v z.2) ω))) (μ.prod μ) :=
  integrable_overlap_difference (I := I → Record) (U := U)
    (L := fun x => density a R (u x)) (L' := fun x => density a R (v x))
    μ (recordWeight p (fun _ => a))
    (integrable_density_difference μ hU hu hv a R)

theorem integral_response_difference_sq_le [SFinite μ] (hU : Integrable U μ) (hu : Continuous u)
    (hv : Continuous v) (hp : p ∈ Set.Icc 0 1) (ha : a ∈ Set.Ioo 0 1)
    (R : ℝ) (hh : ∀ ω, |h ω| ≤ 1) :
    |∫ x, U x * (response p a R h (u x) - response p a R h (v x)) ∂μ|^2 ≤
      ∫ z, U z.1 * U z.2 * (∑ ω, recordWeight p (fun _ => a) ω *
        (density a R (u z.1) ω - density a R (v z.1) ω) *
        (density a R (u z.2) ω - density a R (v z.2) ω)) ∂(μ.prod μ) := by
  simp_rw [response_sub_eq ha]
  exact integral_difference_sq_le (I := I → Record) (U := U)
    (L := fun x => density a R (u x)) (L' := fun x => density a R (v x)) μ
    (recordWeight_nonneg hp (fun _ => ⟨ha.1.le, ha.2.le⟩)) (sum_recordWeight p (fun _ => a))
    hh (integrable_density_difference μ hU hu hv a R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
