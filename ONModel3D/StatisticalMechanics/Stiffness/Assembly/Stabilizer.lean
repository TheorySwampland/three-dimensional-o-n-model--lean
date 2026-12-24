module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Unique
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Result

/-! The upper bound for planes tilted against the mean gives both the product
law and the zero response of the rotations which fix the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- In an ordered phase the response of a plane times the spin amplitude is at
most the squared length of the mean inside the plane. -/
def HasPlaneBound (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (e : Spin N) : Prop :=
  ∀ X Y : Spin N, ⟪X.val,Y.val⟫_ℝ = 0 → ⟪Y.val,e.val⟫_ℝ = 0 → 0 < ⟪X.val,e.val⟫_ℝ →
    ∀ r A : ℝ, HasResponse β ν (planeRotation X Y) (planeRotation X Y) r →
      HasSpinAmplitude ν e A → r * A ≤ (spontaneousMagnetization N β * ⟪X.val,e.val⟫_ℝ) ^ 2

namespace Assembly

/-- A coordinate axis as a spin. -/
def pole (a : Fin N) : Spin N := ⟨EuclideanSpace.single a 1,by simp⟩

theorem inner_pole {a b : Fin N} (h : a ≠ b) : ⟪(pole a).val,(pole b).val⟫_ℝ = 0 := by
  simp [pole,EuclideanSpace.inner_single_left,h]

theorem planeRotation_pole (a b : Fin N) :
    planeRotation (pole a) (pole b) = basicRotation a b := rfl

/-- The unit vector halfway between two axes. -/
def middle (a b : Fin N) (h : a ≠ b) : Spin N :=
  ⟨(Real.sqrt 2)⁻¹ • ((pole a).val + (pole b).val),by
    have hn : ‖(pole a).val + (pole b).val‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _),norm_add_sq_real,inner_pole h]
      norm_num
    rw [mem_sphere_zero_iff_norm,norm_smul,hn,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)⟩

theorem planeRotation_middle (a b q : Fin N) (h : a ≠ b) :
    planeRotation (middle a b h) (pole q) =
      (Real.sqrt 2)⁻¹ • (basicRotation a q + basicRotation b q) := by
  ext1 v
  simp only [planeRotation,middle,basicRotation,pole,sub_apply,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,real_inner_smul_left,inner_add_left]
  module

end Assembly

open Assembly

theorem product_of_bound (hβ : 0 < β) (hν : IsPhase β ν) {a q : Fin N} (hq : q ≠ a)
    (hm : magnetization ν = spontaneousMagnetization N β • (pole a).val)
    (hb : HasPlaneBound β ν (pole a)) {r A : ℝ}
    (hr : HasResponse β ν (basicRotation a q) (basicRotation a q) r)
    (hA : HasSpinAmplitude ν (pole a) A) (hp : 0 < A) (hN : 2 ≤ N.val) :
    r * A = spontaneousMagnetization N β ^ 2 := by
  refine le_antisymm ?_ (ward_lower hβ hν hq hm rfl (hasTwistSymbols hN hβ hν)
    (hasSpinSymbols hβ hν) hr hA hp)
  have h := hb (pole a) (pole q) (inner_pole hq.symm) (inner_pole hq) (by simp) r A hr hA
  simpa using h

theorem stabilizer_of_bound (hβ : 0 < β) (hν : IsPhase β ν) {a p q : Fin N} (hp : p ≠ a)
    (hq : q ≠ a) (hpq : p ≠ q)
    (hm : magnetization ν = spontaneousMagnetization N β • (pole a).val)
    (hb : HasPlaneBound β ν (pole a)) {A : ℝ}
    (hA : HasSpinAmplitude ν (pole a) A) (hA0 : 0 < A) (hN : 2 ≤ N.val) :
    HasResponse β ν (basicRotation p q) (basicRotation p q) 0 := by
  have ht := hasTwistSymbols hN hβ hν
  obtain ⟨r,-,hr⟩ := exists_response hN hβ hν ht _ (basicRotation_skew a q)
  obtain ⟨s,hs0,hs⟩ := exists_response hN hβ hν ht _ (basicRotation_skew p q)
  have hprod := product_of_bound hβ hν hq hm hb hr hA hA0 hN
  have hf : rotateLaw (Generator.flip p) ν = ν := hν.rotate_eq hβ hm _ (Generator.flip_fix hp)
  have hc₁ : HasResponse β ν (basicRotation a q) (basicRotation p q) 0 :=
    Generator.response_of_twist_zero (Generator.twist_flip_zero hf (by
      simp [Generator.sign,hp.symm,hpq.symm]))
  have hc₂ : HasResponse β ν (basicRotation p q) (basicRotation a q) 0 :=
    Generator.response_of_twist_zero (Generator.twist_flip_zero hf (by
      simp [Generator.sign,hp.symm,hpq.symm]))
  have hsum := Generator.response_add_left (Generator.response_add_right hr hc₁)
    (Generator.response_add_right hc₂ hs)
  have hmid := Generator.response_smul_left (Real.sqrt 2)⁻¹
    (Generator.response_smul_right (Real.sqrt 2)⁻¹ hsum)
  rw [← planeRotation_middle a p q hp.symm] at hmid
  have hi : ⟪(middle a p hp.symm).val,(pole a).val⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    simp [middle,real_inner_smul_left,inner_add_left,inner_pole hp]
  have h := hb (middle a p hp.symm) (pole q) (by
      simp [middle,real_inner_smul_left,inner_add_left,inner_pole hq.symm,inner_pole hpq])
    (inner_pole hq) (by rw [hi]; positivity) _ A hmid hA
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv,Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [hi,mul_pow,pow_two (Real.sqrt 2)⁻¹,h2,← mul_assoc,h2,← hprod] at h
  have hs1 : s = 0 := le_antisymm (by nlinarith) hs0
  exact hs1 ▸ hs

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
