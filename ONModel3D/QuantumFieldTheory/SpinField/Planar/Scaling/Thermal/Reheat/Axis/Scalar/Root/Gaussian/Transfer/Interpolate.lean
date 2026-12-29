module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.First
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolate the full first moment above dimension three
with the third moment from a spatial iteration just below three.
The resulting second moment retains a strictly positive gain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Infrared.Panel.White
open Tower (Cost First Local)
open Tower.Scale (decay decay_ratio)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r R n : ℕ} {p q K : ℝ}

variable {δ : ℝ}

private theorem interpolate {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {x B : ℝ} (hx : 0 < x) (hB : 1 ≤ B) (hf : Continuous f)
    (hn : ∀ σ, 0 ≤ f σ)
    (h₁ : (∫ σ, f σ ∂μ) ≤ B * x ^ (3 + 7*δ))
    (h₃ : (∫ σ, f σ ^ 3 ∂μ) ≤ (B * x ^ (3-δ)) ^ 3) :
    (∫ σ, (f σ)^2 ∂μ) ≤ (B * x ^ (3+δ)) ^ 2 := by
  have hs := FixedCenter.Large.Cylinder.sq_integral_mul_le (ρ := μ) hf.sqrt (hf.sqrt.mul hf)
  have h₂ (σ) : Real.sqrt (f σ) * (Real.sqrt (f σ) * f σ) = (f σ)^2 := by
    rw [← mul_assoc,Real.mul_self_sqrt (hn σ),sq]
  have h₄ (σ) : (Real.sqrt (f σ) * f σ)^2 = f σ ^ 3 := by
    rw [mul_pow,Real.sq_sqrt (hn σ)]
    ring
  simp only [Pi.mul_apply,h₂,h₄,Real.sq_sqrt (hn _)] at hs
  refine (sq_le_sq₀ (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp
    (hs.trans ((mul_le_mul h₁ h₃ (integral_nonneg fun σ => pow_nonneg (hn σ) 3)
      (by positivity)).trans_eq ?_))
  rw [← pow_mul,mul_pow,mul_pow,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_mul_natCast hx.le,mul_mul_mul_comm,← Real.rpow_add hx]
  congr 1
  · ring
  · congr 1
    push_cast
    ring

theorem strict (ht : Current.BoundedTwist) (hK : 1 ≤ K) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {b : Length.Band} {A : Cost} {r R : ℕ},
      Local b A → 1 ≤ r → 4*r ≤ R → First b A (decay (3+7*δ)) K r R →
      (∫ σ, (A (box R) (box r) σ)^2 ∂(XY.freeState b).toMeasure) ≤
        (B * ((r:ℝ)/R)^(3+δ))^2 := by
  have h₁ : 0 < 3 - δ := by linarith only [hd']
  have h₂ : 3 - δ < 3 := sub_lt_self _ hd
  obtain ⟨M,hM,hm⟩ := full ht (by positivity : 0 ≤ 3+7*δ) hK
  obtain ⟨C,hC,hc⟩ := Tower.center ht hK h₁ h₂ 3 (by decide)
  refine ⟨max M C,hM.trans (le_max_left _ _),?_⟩
  intro b A r R h hr hR hf
  have h₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 1 ≤ R := by omega
  have hx : 0 < (r:ℝ)/R := div_pos h₀ (Nat.cast_pos.mpr hR')
  refine interpolate hx (hM.trans (le_max_left _ _)) (h.continuous _ _) (h.nonneg _ _) ?_ ?_
  · exact (hm h hr hR hf).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  have hs := Tower.Scale.weaken (Tower.Scale.decay_scale h₁ h₂) hK
  have hv := hc hs h hr (by omega : r ≤ R)
    (weaken hr hK (by linarith only [hd] : 3-δ ≤ 3+7*δ) hf) 0
  rw [Tower.centered,Tower.centered,ratio hr hR'] at hv
  exact hv.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer
