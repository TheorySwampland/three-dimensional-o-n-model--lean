module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Definition
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A separated family of unit interval readings has an exponential
moment bound by expanding the product over all subfamilies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {r : Site → Ω → ℝ}

def Separate (S : Finset Site) : Prop :=
  (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖)

theorem Separate.subset {S T : Finset Site} (h : Separate S) (ht : T ⊆ S) : Separate T :=
  Set.Pairwise.mono (show (T : Set Site) ⊆ S from ht) h

def Small (ν : Measure Ω) (r : Site → Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ S : Finset Site, Separate S → (∫ ω, ∏ i ∈ S, r i ω ∂ν) ≤ ε ^ S.card

private theorem chord {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    Real.exp (t*z) ≤ 1 + Real.exp t * z := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0) hz.1
    (sub_nonneg.mpr hz.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  rw [mul_comm]
  linarith only [h,hz.1]

def tilt (r : Site → Ω → ℝ) (t : ℝ) (S : Finset Site) (ω : Ω) :=
  Real.exp (t * ∑ i ∈ S, r i ω)

theorem tilt_measurable (hr : ∀ i, Measurable (r i)) (t : ℝ) (S : Finset Site) :
    Measurable (tilt r t S) :=
  (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => hr i)).exp

omit [MeasurableSpace Ω] in
theorem tilt_le (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset Site) (ω : Ω) : tilt r t S ω ≤ Real.exp (t*S.card) := by
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
    Finset.sum_le_sum (s := S) (fun i _ => (hb i ω).2)

theorem tilt_integrable (hr : ∀ i, Measurable (r i))
    (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (S : Finset Site) :
    Integrable (tilt r t S) ν :=
  (integrable_const _).mono_nonneg (tilt_measurable hr t S).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall (tilt_le hb ht S))

theorem Small.tilt_integral {t : ℝ} (h : Small ν r (Real.exp (-t)))
    (hr : ∀ i, Measurable (r i)) (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) {S : Finset Site} (hs : Separate S) :
    (∫ ω, tilt r t S ω ∂ν) ≤ (2:ℝ)^S.card := by
  let f (T : Finset Site) (ω : Ω) := Real.exp t ^ T.card * ∏ i ∈ T, r i ω
  have hi (T : Finset Site) : Integrable (f T) ν := by
    apply Integrable.const_mul
    refine (integrable_const (1 : ℝ)).mono_nonneg
      (Finset.measurable_fun_prod _ fun i _ => hr i).aestronglyMeasurable
      (Eventually.of_forall fun ω => Finset.prod_nonneg (fun i _ => (hb i ω).1)) ?_
    refine Eventually.of_forall fun ω => ?_
    simpa only [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (s := T) (fun i _ => (hb i ω).1) (fun i _ => (hb i ω).2)
  have hu (ω : Ω) : tilt r t S ω ≤ ∑ T ∈ S.powerset, f T ω := by
    rw [tilt,Finset.mul_sum,Real.exp_sum]
    refine (Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      (fun i _ => chord (hb i ω) t)).trans_eq ?_
    rw [Finset.prod_one_add]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,f]
  refine (integral_mono (tilt_integrable hr hb ht S)
    (integrable_finsetSum S.powerset fun T _ => hi T) hu).trans ?_
  rw [integral_finsetSum _ (fun T _ => hi T)]
  have he (T) (hT : T ∈ S.powerset) : (∫ ω, f T ω ∂ν) ≤ 1 := by
    unfold f
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h T (hs.subset (Finset.mem_powerset.mp hT)))
      (by positivity : 0 ≤ Real.exp t ^ T.card)).trans_eq ?_
    rw [← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_pow]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset,
    Nat.cast_pow,Nat.cast_ofNat] using Finset.sum_le_sum he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
