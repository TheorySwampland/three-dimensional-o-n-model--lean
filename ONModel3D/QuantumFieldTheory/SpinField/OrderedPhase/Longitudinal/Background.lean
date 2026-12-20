module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Kernel
public import Mathlib.Probability.Moments.Variance

/-! For a nonnegative background field, sum the codimension-two
covariance estimate with the product of the two site weights. This
controls a variance by an uncentered second moment of a free axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Critical.Charge
open Critical.Charge.Needle (probe continuous_probe)
open Critical.Activation (avg_const_mul avg_sum continuous_component component)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]
    {g : T → Transverse i j → ℝ}

/-- The normalized site-weighted law in the same convention as chargeMean. -/
def backgroundLaw (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g) :
    ProbabilityMeasure (T → Spin N) :=
  ⟨(spinProduct N T).tilted (fun η => Real.log (chargeWeight β π i j g η)), by
    apply isProbabilityMeasure_tilted
    simp only [Real.exp_log (hg.weight_pos β π _)]
    exact (hg.continuous_weight β π).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem integral_backgroundLaw (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (F : (T → Spin N) → ℝ) :
    (∫ η, F η ∂(backgroundLaw β π hg).toMeasure) = chargeMean β π i j g F := by
  simp only [backgroundLaw, ProbabilityMeasure.coe_mk, integral_tilted,
    Real.exp_log (hg.weight_pos β π _), chargeMean, chargePartition, smul_eq_mul, ← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; rw [mul_comm,mul_div_assoc])

private theorem chargeMean_sum (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (h : T → ℝ) (F : T → (T → Spin N) → ℝ) (hc : ∀ u, Continuous (F u)) :
    chargeMean β π i j g (fun η => ∑ u, h u * F u η) =
      ∑ u, h u * chargeMean β π i j g (F u) := by
  refine (avg_sum β π hg Finset.univ (fun u η => h u * F u η)
    (fun u _ => (hc u).const_mul _)).trans ?_
  exact Finset.sum_congr rfl fun u _ => avg_const_mul β π g (h u) (F u)

private theorem chargeMean_sum_sq (β : ℝ) (π : Site →+ T) (hg : IsChargeWeight i j g)
    (h : T → ℝ) (F : T → (T → Spin N) → ℝ) (hc : ∀ u, Continuous (F u)) :
    chargeMean β π i j g (fun η => (∑ u, h u * F u η)^2) =
      ∑ u, ∑ v, h u * h v * chargeMean β π i j g (fun η => F u η * F v η) := by
  let A (u v : T) (η : T → Spin N) := F u η * F v η
  have hA (u v) : Continuous (A u v) := (hc u).mul (hc v)
  have he (η : T → Spin N) :
      (∑ u, h u * F u η)^2 = ∑ u, ∑ v, h u * h v * A u v η := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      mul_mul_mul_comm _ _ _ _
  simp only [he]
  refine (avg_sum β π hg Finset.univ (fun u η => ∑ v, h u * h v * A u v η)
    (fun u _ => continuous_finsetSum _ fun v _ => (hA u v).const_mul _)).trans ?_
  exact Finset.sum_congr rfl fun u _ =>
    chargeMean_sum β π hg (fun v => h u * h v) (A u) (hA u)

theorem background_variance_bound (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (d : Transverse i j) (hd : ‖d‖ = 1) (h : T → ℝ)
    (hh : ∀ u, 0 ≤ h u) :
    chargeMean β π i j g (fun η => (∑ u, h u * probe d u η)^2) -
      (chargeMean β π i j g (fun η => ∑ u, h u * probe d u η))^2 ≤
    chargeMean β π i j g (fun η => (∑ u, h u * (η u).val i)^2) := by
  change _ ≤ chargeMean β π i j g (fun η => (∑ u, h u * component i u η)^2)
  rw [chargeMean_sum_sq β π hg h (probe d) (continuous_probe d),
    chargeMean_sum β π hg h (probe d) (continuous_probe d),
    chargeMean_sum_sq β π hg h (component i) (continuous_component i),
    sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_mul_mul_comm (h u) (chargeMean _ _ _ _ _ _), ← mul_sub]
  have hu := chargeCov_bound hij hβ π g hg d d u v
  simp only [hd, one_mul] at hu
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) (mul_nonneg (hh u) (hh v))

/-- A tilted probability measure can be supplied directly once its
continuous expectations have been identified with the weighted law. -/
theorem variance_le_background (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (d : Transverse i j) (hd : ‖d‖ = 1) (h : T → ℝ)
    (hh : ∀ u, 0 ≤ h u) {ρ : Measure (T → Spin N)} [IsProbabilityMeasure ρ]
    (hρ : ∀ F : (T → Spin N) → ℝ, Continuous F → (∫ η, F η ∂ρ) = chargeMean β π i j g F) :
    variance (fun η => ∑ u, h u * probe d u η) ρ ≤ ∫ η, (∑ u, h u * (η u).val i)^2 ∂ρ := by
  have hc : Continuous (fun η => ∑ u, h u * probe d u η) :=
    continuous_finsetSum _ fun u _ => (continuous_probe d u).const_mul _
  have ht : Continuous (fun η : T → Spin N => ∑ u, h u * (η u).val i) :=
    continuous_finsetSum _ fun u _ => (continuous_component i u).const_mul _
  rw [variance_eq_sub (hc.memLp_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.pow_apply]
  rw [hρ (fun η => (∑ u, h u * probe d u η)^2) (hc.pow 2), hρ _ hc,
    hρ (fun η => (∑ u, h u * (η u).val i)^2) (ht.pow 2)]
  exact background_variance_bound hij hβ π hg d hd h hh

theorem variance_backgroundLaw_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (hg : IsChargeWeight i j g) (d : Transverse i j) (hd : ‖d‖ = 1) (h : T → ℝ)
    (hh : ∀ u, 0 ≤ h u) :
    variance (fun η => ∑ u, h u * probe d u η) (backgroundLaw β π hg).toMeasure ≤
      ∫ η, (∑ u, h u * (η u).val i)^2 ∂(backgroundLaw β π hg).toMeasure :=
  variance_le_background hij hβ π hg d hd h hh (fun F _ => integral_backgroundLaw β π hg F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
