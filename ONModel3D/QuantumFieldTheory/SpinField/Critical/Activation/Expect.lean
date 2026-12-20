module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field

/-! Change of weight for Charge.chargeMean, including the initial
homogeneous field and its periodic extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] [Fintype T]
  {g f : Weight T i j} {F G : PeriodicConfig N T → ℝ}

abbrev avg (β : ℝ) (q : Site →+ T) (g : Weight T i j) (F : PeriodicConfig N T → ℝ) : ℝ :=
  chargeMean β q i j g F

variable (β : ℝ) (q : Site →+ T)

theorem weighted_integrable (hg : IsChargeWeight i j g) (hF : Continuous F) :
    Integrable (fun η => F η * chargeWeight β q i j g η) (spinProduct N T) :=
  (hF.mul (hg.continuous_weight β q)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem avg_const (hg : IsChargeWeight i j g) (c : ℝ) :
    avg β q g (fun _ => c) = c := by
  rw [avg,chargeMean,integral_const_mul]
  exact mul_div_cancel_right₀ _ (hg.partition_pos _ _).ne'

theorem avg_mono (hg : IsChargeWeight i j g) (hF : Continuous F) (hG : Continuous G)
    (h : ∀ η, F η ≤ G η) : avg β q g F ≤ avg β q g G :=
  div_le_div_of_nonneg_right (integral_mono (weighted_integrable β q hg hF)
    (weighted_integrable β q hg hG)
    fun η => mul_le_mul_of_nonneg_right (h η) (hg.weight_pos β q η).le)
    (hg.partition_pos β q).le

theorem avg_bounds (hg : IsChargeWeight i j g) (hF : Continuous F)
    {a b : ℝ} (h : ∀ η, a ≤ F η ∧ F η ≤ b) :
    a ≤ avg β q g F ∧ avg β q g F ≤ b := by
  constructor
  · exact (avg_const β q hg a).symm.le.trans
      (avg_mono β q hg continuous_const hF fun η => (h η).1)
  · exact (avg_mono β q hg hF continuous_const fun η => (h η).2).trans_eq (avg_const β q hg b)

theorem avg_add (hg : IsChargeWeight i j g) (hF : Continuous F) (hG : Continuous G) :
    avg β q g (fun η => F η + G η) = avg β q g F + avg β q g G := by
  simp only [avg,chargeMean,add_mul]
  rw [integral_add (weighted_integrable β q hg hF) (weighted_integrable β q hg hG),add_div]

theorem avg_const_mul (g : Weight T i j) (c : ℝ) (F : PeriodicConfig N T → ℝ) :
    avg β q g (fun η => c * F η) = c * avg β q g F := by
  simp only [avg,chargeMean,mul_assoc,integral_const_mul,mul_div_assoc]

theorem avg_sum {ι : Type} (hg : IsChargeWeight i j g)
    (S : Finset ι) (f : ι → PeriodicConfig N T → ℝ) (hf : ∀ x ∈ S, Continuous (f x)) :
    avg β q g (fun η => ∑ x ∈ S, f x η) = ∑ x ∈ S, avg β q g (f x) := by
  simp only [avg,chargeMean,Finset.sum_mul]
  rw [integral_finsetSum _ (fun x hx => weighted_integrable β q hg (hf x hx)),
    Finset.sum_div]

theorem weight_mul (g f : Weight T i j) (η : PeriodicConfig N T) :
    chargeWeight β q i j (g*f) η = multiplier f η * chargeWeight β q i j g η := by
  change torusWeight β q η * multiplier (g*f) η =
    multiplier f η * (torusWeight β q η * multiplier g η)
  rw [multiplier_mul]
  ring

theorem avg_multiplier (g f : Weight T i j) :
    avg β q g (multiplier f) = chargePartition β q i j (g*f) / chargePartition β q i j g := by
  simp only [avg,chargeMean,chargePartition,weight_mul]

theorem partition_mul (hg : IsChargeWeight i j g) (f : Weight T i j) :
    chargePartition β q i j (g*f) = chargePartition β q i j g * avg β q g (multiplier f) := by
  rw [avg_multiplier,mul_div_cancel₀ _ (hg.partition_pos _ _).ne']

theorem avg_reweight (hg : IsChargeWeight i j g) (f : Weight T i j)
    (F : PeriodicConfig N T → ℝ) :
    avg β q (g*f) F = avg β q g (fun η => F η * multiplier f η) / avg β q g (multiplier f) := by
  rw [avg_multiplier,avg,chargeMean,avg,chargeMean,
    div_div_div_cancel_right₀ (hg.partition_pos β q).ne']
  simp only [weight_mul,mul_assoc]

omit [AddCommGroup T] in
theorem multiplier_homogeneous (e : Residual i j) (h : ℝ) (η : PeriodicConfig N T) :
    multiplier (homogeneous T e h) η = Real.exp (h * total e.val η) := by
  rw [total,Finset.mul_sum,Real.exp_sum]
  rfl

theorem weight_homogeneous (e : Residual i j) (h : ℝ) (η : PeriodicConfig N T) :
    chargeWeight β q i j (homogeneous T e h) η =
      Real.exp (h * total e.val η) * torusWeight β q η := by
  rw [← multiplier_homogeneous,mul_comm]
  rfl

theorem avg_homogeneous (e : Residual i j) (h : ℝ) (F : PeriodicConfig N T → ℝ) :
    avg β q (homogeneous T e h) F = ∫ η, F η ∂(fieldLaw β q e.val h).toMeasure := by
  rw [integral_fieldLaw,fieldFactor,integral_torusLaw,integral_torusLaw,
    div_div_div_cancel_right₀ (torusPartition_pos N β q).ne']
  simp only [avg,chargeMean,chargePartition,weight_homogeneous,mul_assoc]

theorem avg_extend (e : Residual i j) (h : ℝ) {G : SpinConfiguration N → ℝ}
    (hc : Continuous G) : avg β q (homogeneous T e h) (fun η => G (extendPeriod q η)) =
      ∫ σ, G σ ∂(fieldState β q e.val h).toMeasure := by
  rw [avg_homogeneous,fieldState,integral_periodLaw q _ hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
