module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Gaussian
public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Covariance
import Mathlib.Tactic

/-! Characteristic function of the two real layers on one Gaussian bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

open FixedCenter.Four

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem bridge_variance (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    Mehler.variance u v * Mehler.slope u v ^ 2 + Mehler.bridge u v = Mehler.variance u v := by
  have h₁ := (sub_pos.mpr (Mehler.mul_mem hu hv).2).ne'
  have h₂ := (add_pos zero_lt_one (Mehler.mul_mem hu hv).1).ne'
  rw [Mehler.variance, Mehler.slope, Mehler.bridge, show 1 - (u*v)^2 =
      (1-u*v)*(1+u*v) by ring]
  field_simp
  ring

theorem shear_variance (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (a b : I → ℝ) :
    Mehler.variance u v * ((a + Mehler.slope u v • b) ⬝ᵥ (a + Mehler.slope u v • b)) +
      Mehler.bridge u v * (b ⬝ᵥ b) =
    Mehler.variance u v * (a ⬝ᵥ a + b ⬝ᵥ b) + 2 * Mehler.cross u v * (a ⬝ᵥ b) := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm b a]
  rw [← Mehler.slope_variance hu hv]
  linear_combination (b ⬝ᵥ b) * bridge_variance hu hv

theorem wave_shear (u v : ℝ) (a b : I → ℝ) (p : Mehler.Pair I) :
    wave (a ⬝ᵥ (Mehler.shear I u v p).1 + b ⬝ᵥ (Mehler.shear I u v p).2) =
      wave ((a + Mehler.slope u v • b) ⬝ᵥ p.1) * wave (b ⬝ᵥ p.2) := by
  rw [← wave_add, Mehler.shear_apply]
  simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_dotProduct, add_assoc]

theorem bridge (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (a b : I → ℝ) :
    (∫ p, wave (a ⬝ᵥ p.1 + b ⬝ᵥ p.2) ∂Mehler.law I u v) =
      decay (Mehler.variance u v * (a ⬝ᵥ a + b ⬝ᵥ b) + 2 * Mehler.cross u v * (a ⬝ᵥ b)) := by
  have hs := Mehler.shear_preserving I hu hv
  have hm : Measurable (fun p : Mehler.Pair I => wave (a ⬝ᵥ p.1 + b ⬝ᵥ p.2)) := by
    unfold wave dotProduct
    fun_prop
  rw [← hs.map_eq, integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [wave_shear]
  rw [Mehler.source, integral_prod_mul (fun x => wave ((a + Mehler.slope u v • b) ⬝ᵥ x))
    (fun y => wave (b ⬝ᵥ y)), ← shear_variance hu hv, decay_add]
  exact congrArg₂ (· * ·) (gaussian (Mehler.variance_pos hu hv).le _)
    (gaussian (Mehler.bridge_pos hu hv).le _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
