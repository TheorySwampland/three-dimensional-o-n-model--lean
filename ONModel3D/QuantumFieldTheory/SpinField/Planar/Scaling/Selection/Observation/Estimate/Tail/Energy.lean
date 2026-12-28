module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Energy
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space

/-! The two moving cutoffs make an absolutely integrable change in
the original residual, and a summable change on every logarithmic
mesh. The derivative and the finite residual have the same tail
square-integrability criterion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical NonGaussian Filter MeasureTheory Set
open Speed (spacing error)
open Observation.Lattice (value)
open Contact (away retained width restricted)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ξ τ δ B : ℝ}

theorem measurable_away (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (H : (Fin 2 → Site) → ℝ) (ξ τ : ℝ) :
    Measurable (fun t => away ν (spacing t) (probe ξ τ t p) (width ξ τ t) H) := by
  have ha : Continuous (fun t => (spacing t).val) := Real.continuous_exp.comp continuous_neg
  have hm : Measurable (fun t => meshRadius (spacing t)) :=
    measurable_const.max ha.measurable.inv.nat_floor
  have hw := (measurable_of_countable (amplitude ν)).comp hm
  have he : Measurable (fun t => (scale ξ τ t).val) :=
    ((measurable_id.pow_const ξ).neg.exp).pow_const τ
  have hr : Measurable (width ξ τ) :=
    (((measurable_of_countable (fun z : ℕ => (z : ℝ))).comp hm).mul he).nat_floor
  apply Measurable.tsum
  intro x
  refine ((measurable_of_countable (fun m => retained m x)).comp hr).mul
    (Measurable.mul_const ?_ _)
  refine Finset.measurable_fun_prod _ fun j _ => hw.mul ?_
  have hc : Continuous (fun t => latticePoint (spacing t).val (x j)) :=
    continuous_pi fun _ => ha.mul continuous_const
  simp only [probe, truncate_apply]
  exact (plateau.continuous.measurable.comp (he.smul hc.measurable)).mul
    (p.continuous.comp hc).measurable

theorem measurable_restricted (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (i : Separate.Test) (ξ τ : ℝ) :
    Measurable (fun t => restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i) := by
  have hv : Measurable (fun t => value ν (spacing t) i.l i.f) :=
    Measurable.tsum fun x => (measurable_weight ν i.f x).mul_const (spinMoment ν i.l x)
  have ht : Measurable (fun t => transported ν (spacing t) i.l i.f) :=
    Measurable.tsum fun x => (measurable_weight ν i.f x).mul_const (velocity ν i.l x)
  exact ht.sub (((hv.const_mul (i.n : ℝ)).div ((measurable_away ν p
    (spinMoment ν (fun _ => 0)) ξ τ).const_mul 2)).mul
      (measurable_away ν p (velocity ν (fun _ => 0)) ξ τ))

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t)))
include hν hS hp hξ hξ₁ hτ hδ hB hr

theorem summable_gap (t₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Summable (fun j : ℕ =>
      let t := Speed.time t₀ ℓ j
      residual ν (spacing t) p i - restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i) := by
  obtain ⟨_, _, C, _, _, _, hc⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  apply ((Speed.summable_error t₀ hℓ hξ (lt_min hτ (mul_pos hτ hδ))).mul_left C).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(Speed.tendsto_time t₀ hℓ).eventually hc] with j hj
  exact (Real.norm_eq_abs _).trans_le hj.2.2

theorem integrable_gap :
    ∃ T, IntegrableOn (fun t => residual ν (spacing t) p i -
      restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i) (Ioi T) ∧
      IntegrableOn (fun t => (residual ν (spacing t) p i -
        restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i) ^ 2) (Ioi T) := by
  obtain ⟨_, _, C, _, _, hC, hc⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  have he : IntegrableOn (error (ξ / 2)) (Ioi 0) := by
    change IntegrableOn (fun t : ℝ => Real.exp (-(t ^ (ξ / 2)))) (Ioi 0)
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_exp_neg_rpow (s := 0) (by norm_num) (half_pos hξ)
  let g t := residual ν (spacing t) p i -
    restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i
  have hg : Measurable g := (measurable_residual ν p i).sub (measurable_restricted ν p i ξ τ)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hc.and
    ((Speed.error_rpow_le (half_lt_self hξ) (lt_min hτ (mul_pos hτ hδ))).and
      (eventually_ge_atTop (0 : ℝ))))
  have h (t : ℝ) (ht : t ∈ Ioi T) : ‖g t‖ ≤ C * error (ξ / 2) t := by
    obtain ⟨hu, hv, _⟩ := hT t ht.le
    exact (Real.norm_eq_abs _).trans_le (hu.2.2.trans (mul_le_mul_of_nonneg_left hv hC))
  have hi := he.mono_set (Ioi_subset_Ioi (hT T le_rfl).2.2)
  refine ⟨T, Integrable.mono' (Integrable.const_mul hi C) hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi h),
    Integrable.mono' (Integrable.const_mul hi (C ^ 2)) (hg.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi ?_)⟩
  intro t ht
  have hk := pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2
  rw [mul_pow] at hk
  rw [norm_pow]
  exact hk.trans (mul_le_mul_of_nonneg_left
    (sq_le (Speed.error_pos _ _).le (Speed.error_le_one (hT t ht.le).2.2 _)) (sq_nonneg _))

theorem energy_iff :
    (∃ T, IntegrableOn (fun t => deriv (fun s => Separate.read i
      (law ν S (probeUnit ν S p) (spacing s))) t ^ 2) (Ioi T)) ↔
    ∃ T, IntegrableOn (fun t =>
      restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i ^ 2) (Ioi T) := by
  rw [Estimate.energy_iff hν hS hp i]
  let f t := residual ν (spacing t) p i
  let g t := restricted ν (spacing t) (probe ξ τ t p) (width ξ τ t) i
  have hf : Measurable f := measurable_residual ν p i
  have hg : Measurable g := measurable_restricted ν p i ξ τ
  obtain ⟨T, _, hT⟩ := integrable_gap hν hS hp i hξ hξ₁ hτ hδ hB hr
  constructor
  · rintro ⟨u, hu⟩
    let μ := volume.restrict (Ioi (max T u))
    have hd : MemLp (f - g) 2 μ :=
      (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mpr
        (hT.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
    have hm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
      (hu.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
    refine ⟨max T u, ?_⟩
    have h := hm.sub hd
    rw [sub_sub_cancel] at h
    exact h.integrable_sq
  · rintro ⟨u, hu⟩
    let μ := volume.restrict (Ioi (max T u))
    have hd : MemLp (f - g) 2 μ :=
      (memLp_two_iff_integrable_sq (hf.sub hg).aestronglyMeasurable).mpr
        (hT.mono_set (Ioi_subset_Ioi (le_max_left _ _)))
    have hm : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      (hu.mono_set (Ioi_subset_Ioi (le_max_right _ _)))
    refine ⟨max T u, ?_⟩
    have h := hd.add hm
    rw [sub_add_cancel] at h
    exact h.integrable_sq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
