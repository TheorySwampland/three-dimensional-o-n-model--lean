module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Residual
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The original difference residual is measurable despite the
jumps of the box unit. Its square is integrable on a tail exactly
when the derivative of the normalized observation has this property. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian Filter MeasureTheory Set
open Speed (spacing)
open Observation.Lattice (value)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem measurable_weight (ν : ProbabilityMeasure (SpinConfiguration 2)) {n : ℕ}
    (f : Fin n → RealTest) (x : Fin n → Site) :
    Measurable (fun t => weight ν (spacing t) f x) := by
  have ha : Continuous (fun t => (spacing t).val) := Real.continuous_exp.comp continuous_neg
  have hm : Measurable (fun t => meshRadius (spacing t)) :=
    measurable_const.max ha.measurable.inv.nat_floor
  have hw := (measurable_of_countable (amplitude ν)).comp hm
  refine Finset.measurable_fun_prod _ fun j _ => hw.mul ?_
  have hc : Continuous (fun t => latticePoint (spacing t).val (x j)) :=
    continuous_pi fun _ => ha.mul continuous_const
  exact ((f j).continuous.comp hc).measurable

theorem measurable_residual (ν : ProbabilityMeasure (SpinConfiguration 2)) (p : RealTest)
    (i : Separate.Test) : Measurable (fun t => residual ν (spacing t) p i) := by
  have hv {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) :
      Measurable (fun t => value ν (spacing t) l f) :=
    Measurable.tsum fun x => (measurable_weight ν f x).mul_const (spinMoment ν l x)
  have ht {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) :
      Measurable (fun t => transported ν (spacing t) l f) :=
    Measurable.tsum fun x => (measurable_weight ν f x).mul_const (velocity ν l x)
  exact (ht i.l i.f).sub ((((hv i.l i.f).const_mul (i.n : ℝ)).div
    ((hv (fun _ => 0) (fun _ : Fin 2 => p)).const_mul 2)).mul
      (ht (fun _ => 0) (fun _ : Fin 2 => p)))

private theorem transfer {f g : ℝ → ℝ} {L A C : ℝ} (hL : 0 < L) (hg : Measurable g)
    (h : ∀ᶠ t in atTop, L * |g t| ≤ A * |f t| + C * (spacing t).val ^ 2)
    (hf : ∃ T, IntegrableOn (fun t => f t ^ 2) (Ioi T)) :
    ∃ T, IntegrableOn (fun t => g t ^ 2) (Ioi T) := by
  obtain ⟨T, hT⟩ := hf
  obtain ⟨u, hu⟩ := eventually_atTop.mp (h.and
    ((eventually_ge_atTop T).and (eventually_ge_atTop (0 : ℝ))))
  have hi := hT.mono_set (Ioi_subset_Ioi (hu u le_rfl).2.1)
  have he : Integrable (fun t => (spacing t).val) (volume.restrict (Ioi u)) :=
    integrableOn_exp_neg_Ioi u
  have hm := ((Integrable.const_mul hi (A ^ 2)).add
    (he.const_mul (C ^ 2))).const_mul (2 / L ^ 2)
  refine ⟨u, Integrable.mono' hm (hg.pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi ?_)⟩
  intro t ht
  have h' := hu t ht.le
  have ha : (spacing t).val ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h'.2.2)
  have hs : ((spacing t).val ^ 2) ^ 2 ≤ (spacing t).val := by
    rw [← pow_mul]
    exact pow_le_of_le_one (spacing t).property.le ha (by decide)
  have hk := (pow_le_pow_left₀ (mul_nonneg hL.le (abs_nonneg _)) h'.1 2).trans add_sq_le
  rw [mul_pow, sq_abs, mul_pow, sq_abs, mul_pow C] at hk
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_mul_eq_mul_div,
    le_div_iff₀' (pow_pos hL _)]
  exact hk.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (sq_nonneg _))) zero_le_two)

theorem energy_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) :
    (∃ T, IntegrableOn (fun t => deriv (fun s => Separate.read i
      (law ν S (probeUnit ν S p) (spacing s))) t ^ 2) (Ioi T)) ↔
    ∃ T, IntegrableOn (fun t => residual ν (spacing t) p i ^ 2) (Ioi T) := by
  obtain ⟨L, U, C, hL, -, -, hc⟩ := comparison hν hS hp i
  exact ⟨transfer (A := U) (C := C) zero_lt_one (measurable_residual ν p i)
      (hc.mono fun _ h => by rw [one_mul]; exact h.2),
    transfer (A := 1) (C := C) hL (measurable_deriv _)
      (hc.mono fun _ h => by rw [one_mul]; exact h.1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
