module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Factorial
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Joint
import NonzeroQFT.OSEnvelope

/-! The OS II growth estimate at finite mesh. The same constants work
for every component word and the bound holds also at coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (norm_le_growthSeminorm_mul_prod_decay growthSeminorm_le_schwartzSeminorm
   weighted_norm_le_growthSeminorm)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

theorem growth_nonneg (p : ℕ) (f : Test 2 n) : 0 ≤ growthSeminorm p f :=
  le_trans (by positivity) (weighted_norm_le_growthSeminorm p f 0)

theorem weighted_joint_le (f : Test 2 n) (x : Config 2 n) :
    ‖f x‖ ≤ growthSeminorm (n*4) f * ∏ i, decay (x i) :=
  norm_le_growthSeminorm_mul_prod_decay 4 f x

/-- Uniform full-test growth, without discarding the diagonal. -/
theorem norm_jointSum_le (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (a : Spacing) (S : Finset Site)
    (l : Fin n → Fin N) (f : Test 2 n) :
    ‖jointSum ν a S l f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * growthSeminorm (n*4) f := by
  let w (z : Fin n → ↥S) := jointWeight ν a l (fun i => (z i).val)
  let x (z : Fin n → ↥S) := jointPoint a (fun i => (z i).val)
  have hw (z) : 0 ≤ w z := hp.jointWeight_nonneg a l _
  have hb : (∑ z, w z * ∏ j, decay (x z j)) ≤ growthConstant * (n.factorial : ℝ)^2 :=
    (weighted_product_eq_joint ν a S l (fun _ => decay)).symm.trans_le
      (he.integral_decay_product_le ht hp.twoPoint_nonneg a S l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (growth_nonneg _ _))
  rw [jointSum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  change ‖(w z : ℂ) * f (x z)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z)]
  exact (mul_le_mul_of_nonneg_left (weighted_joint_le f (x z)) (hw z)).trans_eq (by ring)

/-- A continuous majorant at each fixed arity. The OS growth constants
are retained separately from this continuity estimate. -/
theorem continuous_joint_bound (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (n : ℕ) :
    ∃ b : Test 2 n → ℝ, Continuous b ∧ b 0 = 0 ∧
      ∀ a S (l : Fin n → Fin N) f, ‖jointSum ν a S l f‖ ≤ b f := by
  let p := n * 4
  let q : Seminorm ℂ (Test 2 n) :=
    (Finset.Iic (p,p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
  let B := growthConstant * (n.factorial : ℝ)^2
  let C := Real.sqrt (1 + (n : ℝ) * ((2 : ℕ) + (1 : ℝ))) ^ p
  let b (f : Test 2 n) := B * (C * (2^p * q f))
  have hq : Continuous q :=
    (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
  refine ⟨b, ((hq.const_mul _).const_mul _).const_mul _, by simp [b], ?_⟩
  intro a S l f
  exact (norm_jointSum_le ht hp he a S l f).trans
    (mul_le_mul_of_nonneg_left (growthSeminorm_le_schwartzSeminorm p f)
      (mul_nonneg growthConstant_pos.le (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
