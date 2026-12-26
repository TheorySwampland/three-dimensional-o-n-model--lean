module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Reading
import Mathlib.Probability.Moments.IntegrableExpMul

/-! A single Gaussian reading has a uniformly bounded absolute exponential moment
after centering and dividing by the noise scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise

open MeasureTheory ProbabilityTheory Replica Heat
open Real (exp)

theorem gaussian :
    Integrable (fun x => exp |x|) (gaussianReal 0 1) ∧
    (∫ x, exp |x| ∂gaussianReal 0 1) ≤ 2 * exp (1 / 2) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hi := integrable_exp_mul_abs (X := fun x : ℝ => x) h1 h2
  have h := integral_mono hi (h1.add h2) (fun x => by
    simpa only [Pi.add_apply, one_mul, neg_one_mul] using Real.exp_abs_le x)
  rw [integral_add' h1 h2] at h
  have h3 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
  have h4 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
  simp only [mgf, id_eq] at h3 h4
  rw [h3, h4] at h
  exact ⟨by simpa using hi, by simpa [two_mul] using h⟩

theorem bound_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {F : Y → ℝ} {C : ℝ}
    (hT : Measurable T) (he : μ.map T = ν)
    (h : Integrable F ν ∧ (∫ y, F y ∂ν) ≤ C) :
    Integrable (fun x => F (T x)) μ ∧ (∫ x, F (T x) ∂μ) ≤ C := by
  rw [← he] at h
  exact ⟨h.1.comp_measurable hT,
    (integral_map hT.aemeasurable h.1.aestronglyMeasurable).symm.le.trans h.2⟩

variable {V : Type} [Fintype V] {σ : ℝ}
local notation "E" => (V → ℝ)

theorem coordinate (i : V) :
    Integrable (fun g => exp |g i|) (noise V) ∧
    (∫ g, exp |g i| ∂noise V) ≤ 2 * exp (1 / 2) :=
  bound_map (F := fun x : ℝ => exp |x|) (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : V => gaussianReal 0 1) i).map_eq gaussian

theorem direct_bound (μ : Measure E) [IsProbabilityMeasure μ] (hσ : 0 < σ) (i : V) :
    Integrable (fun u => exp |(u.1 i - u.2 i) / σ|) (direct μ σ) ∧
    (∫ u, exp |(u.1 i - u.2 i) / σ| ∂direct μ σ) ≤ 2 * exp (1 / 2) := by
  have hm : Measurable (fun u : E × E => exp |(u.1 i - u.2 i) / σ|) := by fun_prop
  have ht := measurable_fst.prodMk (measurable_read (ι := V) measurable_id σ)
  rw [direct, integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable,
    integral_map ht.aemeasurable hm.aestronglyMeasurable]
  have h := bound_map (measurable_snd (α := E))
    (measurePreserving_snd (μ := μ) (ν := noise V)).map_eq (coordinate i)
  simpa only [Function.comp_def, Heat.read, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sub_add_cancel_left, neg_div, mul_div_cancel_left₀ _ hσ.ne', abs_neg] using! h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise
