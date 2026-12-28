module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
import Mathlib.Tactic.Ring

/-! # Positive character expansion of a magnetic window power

Each step in the squared norm multiplies the current character by the
real part of a dipole. This gives a sum of two character tests with
equal nonnegative coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Budget.Trial

open PhaseDiagram XY
open scoped InnerProductSpace

namespace Character

variable {F Λ : Finset Site} {ν : Channel.State}

def probe (p : Charge ↥F) : C(Channel.Field,ℝ) := observe (chargeTest p 1)

theorem first (hν : IsFreeBoundaryState betaChi ν) (σ : Channel.Field) (hf : F ⊆ Λ)
    (p : Charge ↥F) :
    (∫ η, probe p η ∂(volumeLaw betaChi Λ 0 σ).toMeasure) ≤
      ∫ η, probe p η ∂ν.toMeasure := by
  have hb := NonGaussian.Threshold.betaChi_pos.le
  rw [free_unique hν (freeState_free hb)]
  refine le_trans (b := readings (freeLaw betaChi Λ) (probe p)) ?_
    (readings_le_free_cluster hb le_rfl hf eventually_subset_box (freeState_cluster _) p 1)
  rw [readings,freeLaw,integral_volumeLaw,integral_volumeLaw]
  refine le_of_eq (congrArg (finiteExpectation (N := 2) betaChi Λ 0) ?_)
  funext η
  change chargeTest p 1 (fun i => fillRegion Λ σ η i.val) =
    chargeTest p 1 (fun i => fillRegion Λ aligned η i.val)
  simp only [fillRegion,dite_eq_left (hf (Subtype.property _))]

def dipole (x y : ↥F) : Charge ↥F := evaluation x / evaluation y

theorem inner (x y : ↥F) (η : Channel.Field) :
    probe (dipole x y) η = ⟪(η x.val).val, (η y.val).val⟫_ℝ := by
  rw [inner_eq]
  change re (point (η x.val) / point (η y.val) * 1) = _
  rw [mul_one]

theorem product (p q : Charge ↥F) (η : Channel.Field) :
    probe p η * probe q η = (1/2:ℝ) * (probe (p*q) η + probe (p/q) η) := by
  have h := chargeTest_mul p q 1 1
  rw [mul_one,div_one] at h
  exact congrArg (fun f : C(Pattern 2 F,ℝ) => f (fun i => η i.val)) h

def power (F : Finset Site) (a : ℝ) (k : ℕ) (η : Channel.Field) :=
  (4 * ‖Relay.reading F a η‖)^(2*k)

theorem continuous_power (F : Finset Site) (a : ℝ) (k : ℕ) :
    Continuous (power F a k) :=
  (continuous_const.mul (Relay.continuous_reading F a).norm).pow _

def weighted (a : ℝ) (k : ℕ) (p : Charge ↥F) (η : Channel.Field) :=
  power F a k η * probe p η

theorem continuous_weighted (a : ℝ) (k : ℕ) (p : Charge ↥F) :
    Continuous (weighted a k p) :=
  (continuous_power F a k).mul (probe p).continuous

theorem square (F : Finset Site) (a : ℝ) (η : Channel.Field) :
    (4 * ‖Relay.reading F a η‖)^2 =
      (4 * (a / F.card))^2 * ∑ x : ↥F, ∑ y : ↥F, probe (dipole x y) η := by
  rw [Relay.reading,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,
    ← real_inner_self_eq_norm_sq,sum_inner,mul_pow]
  simp only [inner,inner_sum,mul_assoc]
  simp_rw [← Finset.sum_coe_sort F]

theorem step (a : ℝ) (k : ℕ) (p : Charge ↥F) (η : Channel.Field) :
    weighted a (k+1) p η = (4 * (a / F.card))^2 / 2 *
      ∑ x : ↥F, ∑ y : ↥F, (weighted a k (p*dipole x y) η +
        weighted a k (p/dipole x y) η) := by
  unfold weighted
  rw [show power F a (k+1) η = power F a k η * (4 * ‖Relay.reading F a η‖)^2 by
    rw [power,power,Nat.mul_add,Nat.mul_one,pow_add],square]
  simp only [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have he := congrArg (fun u => ((4 * (a / (F.card:ℝ)))^2 * power F a k η) * u)
    (product p (dipole x y) η)
  exact Eq.trans (by ring) (he.trans (by ring))

end Character

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse
end
