module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRotation
public import NonzeroQFT.AngularGeneration

/-! The joint limit inherits quarter turns from the cubic lattice
group. Negating all internal coordinates kills odd labelled moments,
including insertions at coincident sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_orthogonal coordinatePlaneRotation_mulVec_left
    coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other rotationTestCLM
    rotationTestCLM_apply)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n : ℕ}

theorem spinMoment_odd (hs : IsSpinSymmetric ν) (hn : Odd n)
    (l : Fin n → Fin N) (x : Fin n → Site) : spinMoment ν l x = 0 := by
  have hv (v : SpinSpace N) : LinearIsometryEquiv.neg ℝ v = -v := rfl
  have he := hs.integral_rotate (LinearIsometryEquiv.neg ℝ) (continuous_spinProduct l x)
  simp only [rotate,hv,PiLp.neg_apply,Finset.prod_neg,Finset.card_univ,
    Fintype.card_fin,hn.neg_one_pow,neg_one_mul,integral_neg] at he
  unfold spinMoment
  linarith

theorem odd_zero (h : JointConvergence ν a M L) (hs : IsSpinSymmetric ν)
    (hn : Odd n) (l : Fin n → Fin N) (f : Test 2 n) : M n l f = 0 := by
  have := h.neBot
  have he := h.tendsto n l f
  simp only [jointSum_apply,jointWeight,spinMoment_odd hs hn,mul_zero,Complex.ofReal_zero,
    zero_mul,Finset.sum_const_zero] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem quarter_turn (h : JointConvergence ν a M L) (hc : HasCubicSymmetry ν)
    (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) (f : Test 2 n) :
    M n l (rotationTestCLM (planeRotation i j (Real.pi/2))
      (planeRotation_orthogonal hij _) f) = M n l f := by
  let ε (k : Fin 3) : ℤ := if k = i then -1 else 1
  refine h.cubic hc l (Equiv.swap i j) ε (by intro k; unfold ε; split <;> simp) f _ ?_
  intro x
  rw [rotationTestCLM_apply]
  apply congrArg f
  funext a k
  unfold planeRotation
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two]
  by_cases hki : k = i
  · subst k
    rw [coordinatePlaneRotation_mulVec_left hij]
    simp [ε]
  by_cases hkj : k = j
  · subst k
    rw [coordinatePlaneRotation_mulVec_right hij]
    simp [ε,hij.symm]
  rw [coordinatePlaneRotation_mulVec_other hki hkj,Equiv.swap_apply_of_ne_of_ne hki hkj]
  simp [ε,hki]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
