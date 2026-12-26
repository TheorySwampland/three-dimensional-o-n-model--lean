module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Bridge
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Exponential compensation for a single Gaussian innovation of variance at
most the time step. The coefficient is measurable and may be unbounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

def score (Δ : ℝ) (a y : State ι) :=
  ∑ i, (a i * y i - Δ/2 * (a i)^2)

private theorem exp_single {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ Δ) (a : ℝ) :
    Integrable (fun x => Real.exp (a*x - Δ/2*a^2)) (gaussianReal 0 v.toNNReal) ∧
    (∫ x, Real.exp (a*x - Δ/2*a^2) ∂gaussianReal 0 v.toNNReal) ≤ 1 := by
  simp only [sub_eq_add_neg,Real.exp_add]
  refine ⟨(integrable_exp_mul_gaussianReal a).mul_const _, ?_⟩
  rw [integral_mul_const]
  have h : (∫ x, Real.exp (a*x) ∂gaussianReal 0 v.toNNReal) = Real.exp (v*a^2/2) := by
    change mgf (fun x => x) (gaussianReal 0 v.toNNReal) a = _
    simp only [mgf_fun_id_gaussianReal,Real.coe_toNNReal _ hv,zero_mul,zero_add]
  rw [h, ← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg a)]

theorem exp_one {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ Δ) (a : State ι) :
    Integrable (fun y => Real.exp (score Δ a y)) (step ι v) ∧
    (∫ y, Real.exp (score Δ a y) ∂step ι v) ≤ 1 := by
  let f (i : ι) (x : ℝ) := Real.exp (a i*x - Δ/2*(a i)^2)
  have hh (i) := exp_single hv hle (a i)
  simp only [score,Real.exp_sum,step]
  refine ⟨Integrable.fintype_prod (f := f) (fun i => (hh i).1), ?_⟩
  rw [integral_fintype_prod_eq_prod f]
  exact prod_le_one₀ (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => (hh i).2)

theorem step_bound {v : ℝ} (hv : 0 ≤ v) (hle : v ≤ Δ) (a : State ι) (z : ℝ) :
    Integrable (fun y => Real.exp (z + score Δ a y)) (step ι v) ∧
    (∫ y, Real.exp (z + score Δ a y) ∂step ι v) ≤ Real.exp z := by
  obtain ⟨hi,hb⟩ := exp_one hv hle a
  simp only [Real.exp_add]
  rw [integral_const_mul]
  exact ⟨hi.const_mul _,mul_le_of_le_one_right (Real.exp_pos z).le hb⟩

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → Ξ} {q : Ω → State ι}
  {f : Ξ → ℝ} {a : Ξ → State ι} {v : ℝ}

theorem exp_product (ν : Measure Ξ) [IsProbabilityMeasure ν] (hv : 0 ≤ v) (hle : v ≤ Δ)
    (hf : Measurable f) (ha : Measurable a) (hi : Integrable (fun z => Real.exp (f z)) ν) :
    let g := fun z : Ξ × State ι => Real.exp (f z.1 + score Δ (a z.1) z.2)
    Integrable g (ν.prod (step ι v)) ∧
      (∫ z, g z ∂ν.prod (step ι v)) ≤ ∫ z, Real.exp (f z) ∂ν := by
  intro g
  have hm : Measurable g := by unfold g score; fun_prop
  have hh (z : Ξ) := step_bound hv hle (a z) (f z)
  have hle' (z : Ξ) : (∫ y, g (z,y) ∂step ι v) ≤ Real.exp (f z) := (hh z).2
  have hp (z) : 0 ≤ g z := (Real.exp_pos _).le
  have hu : Integrable (fun z => ∫ y, g (z,y) ∂step ι v) ν := by
    refine hi.mono' hm.aestronglyMeasurable.integral_prod_right' (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => hp _)]
    exact hle' z
  have hg : Integrable g (ν.prod (step ι v)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun z => (hh z).1,?_⟩
    simpa only [Real.norm_of_nonneg (hp _)] using hu
  rw [integral_prod _ hg]
  exact ⟨hg, integral_mono hu hi hle'⟩

theorem exp_step (hp : Measurable p) (hq : MeasurePreserving q μ (step ι v))
    (hind : IndepFun p q μ) (hv : 0 ≤ v) (hle : v ≤ Δ)
    (hf : Measurable f) (ha : Measurable a)
    (hi : Integrable (fun ω => Real.exp (f (p ω))) μ) :
    Integrable (fun ω => Real.exp (f (p ω) + score Δ (a (p ω)) (q ω))) μ ∧
      (∫ ω, Real.exp (f (p ω) + score Δ (a (p ω)) (q ω)) ∂μ) ≤ ∫ ω, Real.exp (f (p ω)) ∂μ := by
  have hu : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have hij : MeasurePreserving (fun ω => (p ω, q ω)) μ ((μ.map p).prod (step ι v)) :=
    ⟨hp.prodMk hq.measurable, (hind.map_prod_eq_prod_map_map hp.aemeasurable
      hq.measurable.aemeasurable).trans (by rw [hq.map_eq])⟩
  have hi' := (integrable_map_measure hf.exp.aestronglyMeasurable hp.aemeasurable).mpr hi
  obtain ⟨h₁,h₂⟩ := exp_product (μ.map p) hv hle hf ha hi'
  refine ⟨hij.integrable_comp_of_integrable h₁,?_⟩
  rw [← hij.map_eq, integral_map hij.measurable.aemeasurable
    (by rw [hij.map_eq]; exact h₁.aestronglyMeasurable),
    integral_map hp.aemeasurable hf.exp.aestronglyMeasurable] at h₂
  exact h₂

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
