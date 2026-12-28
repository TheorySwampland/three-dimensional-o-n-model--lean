module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-! A one-pair improvement over the square root gives an exponent
strictly larger than the dimension for the two-color six-pair event.
Use the same constant throughout the family of punctured windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics Filter MeasureTheory Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Arm (BondState window)
open Arm.Band (firstAt last CollarTail CollarTailAll strict_power_all)
open scoped Classical

variable {σ C K P : ℝ} {t u L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

def price (σ C K P : ℝ) : ℝ :=
  max ((max (1024 * K) 1) ^ (σ * 6)) (2 * P * (2 * (C * (1024 : ℝ) ^ σ)) ^ 6)

theorem price_pos (σ C K P : ℝ) : 0 < price σ C K P :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)) _).trans_le (le_max_left ..)

/-- It suffices to know the single-pair rate at the tested scale.
Short annuli cost at most their full probability mass. -/
theorem rate (hp : Thin.PowerOne σ C K) (hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hL : 64 * (64 * t) ≤ L)
    (hj : ∀ δ : ℝ, 0 ≤ δ →
      Angle.UniformCross (window u L) (firstAt u (64 * t) L) (last u L) δ →
      PairEstimate μ (window u L) (64 * t) L (2 * δ))
    (htail : Arm.Band.Tail μ (window u L) (64 * t) L P) (hP : 0 ≤ P) :
    (∑ ω : BondState (window u L) with BadSix (64*t) L ω, Arm.Band.weight μ ω) ≤
      price σ C K P * ((t:ℝ)/L) ^ (σ * 6) := by
  let D := C * (1024 : ℝ) ^ σ
  let U := (max (1024 * K) 1) ^ (σ * 6)
  let V := 2 * P * (2 * D) ^ 6
  by_cases hfar : 1024 * K * t ≤ L
  · have hr := strict_power_all (u := u) hp hσ hC ht hL hfar
    have hb := (hj _ (by positivity) hr).of_tail htail hP (by omega) hL
    refine hb.trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_right U V)
        (by positivity : 0 ≤ ((t : ℝ) / L) ^ (σ * 6))))
    have he : ((t : ℝ) / L) ^ (σ * 6) = (((t : ℝ) / L) ^ σ) ^ 6 := by
      simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ) / L) σ 6
    rw [he]
    dsimp only [V,D]
    ring
  · have hK : 0 < max (1024 * K) 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hb : (∑ ω : BondState (window u L) with BadSix (64*t) L ω, Arm.Band.weight μ ω) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _ => Arm.Band.weight_nonneg μ ω)).trans_eq (Arm.Band.total μ _)
    refine hb.trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left U V) (by positivity)))
    unfold U
    rw [← Real.mul_rpow hK.le (by positivity),← mul_div_assoc]
    apply Real.one_le_rpow _ (by positivity)
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : 0 < (L:ℝ)),one_mul]
    exact (not_le.mp hfar).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

theorem bandBound (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : Joint) (htail : CollarTail P) (hP : 0 ≤ P) : BandBound (σ * 6) := by
  refine ⟨price σ C K P,price_pos ..,?_⟩
  filter_upwards [eventually_ge_atTop 1,hj,htail] with t ht hj' htail' L hL
  exact rate hp (by linarith) hC ht hL (hj' L hL) (htail' L hL) hP

theorem boundAll (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : JointAll) (htail : CollarTailAll P) (hP : 0 ≤ P) : BoundAll (σ * 6) := by
  refine ⟨price σ C K P,price_pos ..,?_⟩
  filter_upwards [eventually_ge_atTop 1,hj,htail] with t ht hj' htail' u h₁ h₂ L hL n hn
  exact rate hp (by linarith) hC ht hL (hj' u h₁ h₂ L hL n hn) (htail' u h₁ h₂ L hL n hn) hP

theorem exists_bandBound (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : Joint) (htail : CollarTail P) (hP : 0 ≤ P) :
    ∃ a : ℝ, 3 < a ∧ BandBound a :=
  ⟨σ * 6,by linarith,bandBound hp hσ hC hj htail hP⟩

theorem exists_boundAll (hp : Thin.PowerOne σ C K) (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hj : JointAll) (htail : CollarTailAll P) (hP : 0 ≤ P) :
    ∃ a : ℝ, 3 < a ∧ BoundAll a :=
  ⟨σ * 6,by linarith,boundAll hp hσ hC hj htail hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
end
