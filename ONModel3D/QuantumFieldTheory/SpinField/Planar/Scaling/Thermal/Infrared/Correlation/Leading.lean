module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Mass

/-! Integrability of the first coefficient follows from the signed
variation at index zero and pointwise convergence of the physical kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

open QFTInfra.CFT Stress Stress.Geometry
open FirstZero.Ball (reading)

open Stress.Insertion.Radial (Good)
variable {u v : Plane} {r : ℝ}
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (Regular weight_pos weight_pow)
variable {h : Dose.Leg.Geometry K Δ} {e a : ℝ} {w : Layout}

def error (h : Dose.Leg.Geometry K Δ) (e a : ℝ) (A H : Dipole) (w : Layout) (k : ℕ) :=
  (integrand K Δ A H k w - Moment.weight e k * value h e A H w) / Moment.weight a k

variable (hw : Windows A H) (hl : Level h e a)
include hw hl

theorem at_point (w : Layout) :
    Regular (error h e a A H w) (mass A H w * 144) := by
  by_cases hm : mass A H w = 0
  · have he : error h e a A H w = fun _ => 0 := by
      funext k
      simp only [error,integrand,value,hm,zero_mul,mul_zero,sub_zero,zero_div]
    rw [he,hm,zero_mul]
    have hs (j k) : Moment.step (fun _ => 0) j k = 0 := by
      induction k generalizing j with
      | zero => rfl
      | succ k ih => rw [Moment.next,ih,ih,sub_zero]
    constructor
    · intro n
      suffices ∀ j k, Moment.variation (fun _ => 0) n j k = 0 from (this _ _).le
      induction n with
      | zero => intro j k; rw [Moment.variation,hs,abs_zero]
      | succ n ih => intro j k; rw [Moment.variation,ih,ih,zero_add]
    exact tendsto_const_nhds.congr fun _ => (hs _ _).symm
  refine scaled (expansion hl (hw.shell w hm)) (hw.nonneg w) ?_
  intro k
  rw [error,integrand,value]
  ring

theorem error_bound (w : Layout) (k : ℕ) :
    |integrand K Δ A H k w - Moment.weight e k * value h e A H w| ≤
      Moment.weight a k * (mass A H w * 144) := by
  have hh := (at_point hw hl w).1.bounds k 0
  have hm : |error h e a A H w k| ≤ mass A H w * 144 := hh.1.trans hh.2
  rwa [error,abs_div,abs_of_pos (Moment.weight_pos _ _),div_le_iff₀' (Moment.weight_pos _ _)] at hm

theorem value_limit (w : Layout) :
    Tendsto (fun k => integrand K Δ A H k w / Moment.weight e k) atTop
      (𝓝 (value h e A H w)) := by
  have hr : (2:ℝ)^(-a) / (2:ℝ)^(-e) < 1 :=
    (div_lt_one (Real.rpow_pos_of_pos zero_lt_two _)).mpr
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hl.gap))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).mul_const
    (mass A H w * 144)
  rw [zero_mul] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)
  intro k
  rw [Real.dist_eq,div_sub' (Moment.weight_pos e k).ne',abs_div,abs_of_pos (Moment.weight_pos _ _),
    div_pow,← Moment.weight_pow,← Moment.weight_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (error_bound hw hl w k) (Moment.weight_pos _ _).le

variable (hi : ∀ k, Integrable (integrand K Δ A H k))
include hi

theorem value_integrable : Integrable (value h e A H) := by
  have hm : AEStronglyMeasurable (value h e A H) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun k w =>
      integrand K Δ A H k w / Moment.weight e k)
      (fun k => ((hi k).div_const _).aestronglyMeasurable)
      (Eventually.of_forall (value_limit hw hl))
  refine ((hi 0).abs.add (hw.integrable.mul_const 144)).mono' hm (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (hw.value_nonneg hl w)]
  have hh := error_bound hw hl w 0
  simp only [Moment.weight,pow_zero,Real.one_rpow,one_mul] at hh
  change value h e A H w ≤ |integrand K Δ A H 0 w| + mass A H w * 144
  linarith only [(abs_le.mp hh).1,le_abs_self (integrand K Δ A H 0 w)]

theorem value_positive : 0 < ∫ w, value h e A H w := by
  rw [integral_pos_iff_support_of_nonneg (hw.value_nonneg hl) (value_integrable hw hl hi),
    hw.value_support hl]
  exact (integral_pos_iff_support_of_nonneg hw.nonneg hw.integrable).mp hw.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
