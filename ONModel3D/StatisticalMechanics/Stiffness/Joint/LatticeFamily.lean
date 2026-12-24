module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeNull
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeNorm
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Exponential

/-! The joint field as a linear map from tests to families of observables with
bounded moments. The moments of each component are bounded by a continuous
seminorm of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- The moments of each component of the current are controlled by a seminorm. -/
def HasCurrentMoments (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) : Prop :=
  ∀ (n : ℕ) (i : Fin 3), ∃ p : Seminorm ℝ RealTest, Continuous p ∧ ∀ f, ∀ᶠ r : Scale in atTop,
    (∫ σ, currentField β T r (Pi.single i f) σ ^ (2*n) ∂ν.toMeasure) ≤ p f ^ (2*n)

/-- The joint field at one scale as a linear map of the test. -/
def jointLinear (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (v y : SpinSpace N) (r : Scale)
    (σ : SpinConfiguration N) : Test →ₗ[ℝ] ℝ :=
  (currentLinear β T r σ).comp (LinearMap.pi fun i => LinearMap.proj (some i)) +
    ((fluctuation v r σ).comp (directionTest y)).toLinearMap.comp (LinearMap.proj none)

theorem jointLinear_apply (v y : SpinSpace N) (r : Scale) (σ : SpinConfiguration N) (w : Test) :
    jointLinear β T v y r σ w = jointField β T v y r w σ := rfl

/-- The joint field as a family of observables. -/
def family (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (v y : SpinSpace N) :
    Test →ₗ[ℝ] Family N where
  toFun w r := ⟨jointField β T v y r w, continuous_jointField v y r w⟩
  map_add' u w := by
    funext r
    ext σ
    exact (jointLinear β T v y r σ).map_add u w
  map_smul' c w := by
    funext r
    ext σ
    exact (jointLinear β T v y r σ).map_smul c w

theorem family_apply (v y : SpinSpace N) (w : Test) (r : Scale) (σ : SpinConfiguration N) :
    family β T v y w r σ = jointField β T v y r w σ := rfl

theorem jointField_some (v y : SpinSpace N) (i : Fin 3) (f : RealTest) (r : Scale)
    (σ : SpinConfiguration N) :
    jointField β T v y r (Pi.single (some i) f) σ = currentField β T r (Pi.single i f) σ := by
  have h1 : (fun j : Fin 3 => (Pi.single (some i) f : Test) (some j)) = Pi.single i f := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by simpa using h)]
  rw [jointField, h1, spinField, Pi.single_eq_of_ne (by simp), map_zero, map_zero, add_zero]

theorem jointField_none (v y : SpinSpace N) (f : RealTest) (r : Scale) (σ : SpinConfiguration N) :
    jointField β T v y r (spin f) σ = spinField v y r f σ := by
  have h1 : (fun j : Fin 3 => spin f (some j)) = 0 := by
    funext j
    exact spin_some f j
  rw [jointField, h1, ← currentLinear_apply, map_zero, spin_none, zero_add]

theorem exists_spin_moment (hβ : 0 < β) (hν : IsPhase β ν) (y : SpinSpace N) (n : ℕ) :
    ∃ p : Seminorm ℝ RealTest, Continuous p ∧ ∀ f, ∀ᶠ r : Scale in atTop,
      (∫ σ, spinField (magnetization ν) y r f σ ^ (2*n) ∂ν.toMeasure) ≤ p f ^ (2*n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, continuous_const, fun f => .of_forall fun r => by simp⟩
  obtain ⟨D,hD,H⟩ := exists_fluctuation_even_bound hβ
  let A : ℝ := 1 + ((2*n).factorial : ℝ) * Real.exp (1/2) * D^n
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  let q : Seminorm ℝ RealTest := (sampleSeminorm N).comp (directionTest y).toLinearMap
  have hq (f : RealTest) : (A.toNNReal • q) f = A * sampleSeminorm N (directionTest y f) := by
    change A.toNNReal • sampleSeminorm N (directionTest y f) = _
    rw [NNReal.smul_def, Real.coe_toNNReal A (zero_le_one.trans hA), smul_eq_mul]
  refine ⟨A.toNNReal • q, ?_, fun f => ?_⟩
  · simp only [show ⇑(A.toNNReal • q) = _ from funext hq]
    exact continuous_const.mul ((continuous_sampleSeminorm N).comp (directionTest y).continuous)
  filter_upwards [eventually_ge_atTop (⟨1, zero_lt_one⟩ : Scale)] with r hr
  refine (H (Amplitude.ergodic_of_phase hβ hν) rfl hr (directionTest y f) n).trans ?_
  rw [hq, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (apply_nonneg _ _) _)
  exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hA (by omega))

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (y : SpinSpace N)

include hβ hν hJ in
/-- The moments of every component of the joint field are controlled by a seminorm. -/
theorem exists_field_moment (n : ℕ) (a : Option (Fin 3)) :
    ∃ p : Seminorm ℝ RealTest, Continuous p ∧ ∀ f, ∀ᶠ r : Scale in atTop,
      (∫ σ, family β T (magnetization ν) y (Pi.single a f) r σ ^ (2*n) ∂ν.toMeasure) ≤
        p f ^ (2*n) := by
  cases a with
  | none =>
    obtain ⟨p,hp,h⟩ := exists_spin_moment hβ hν y n
    refine ⟨p, hp, fun f => (h f).mono fun r hr => ?_⟩
    simp only [family_apply]
    exact (integral_congr_ae (.of_forall fun σ =>
      congrArg (· ^ (2*n)) (jointField_none _ y f r σ))).trans_le hr
  | some i =>
    obtain ⟨p,hp,h⟩ := hJ n i
    refine ⟨p, hp, fun f => (h f).mono fun r hr => ?_⟩
    simp only [family_apply, jointField_some]
    exact hr

include hβ hν hJ in
theorem family_mem (w : Test) : family β T (magnetization ν) y w ∈ tempered ν := by
  rw [← Finset.univ_sum_single w, map_sum]
  refine Subalgebra.sum_mem _ fun a _ => mem_tempered.mpr fun n => ?_
  obtain ⟨p,_,h⟩ := exists_field_moment hβ hν hJ y n a
  exact ⟨_, h (w a)⟩

/-- The joint field with values in the algebra of families with bounded moments. -/
def fieldMap : Test →ₗ[ℝ] tempered ν :=
  (family β T (magnetization ν) y).codRestrict (Subalgebra.toSubmodule (tempered ν))
    (family_mem hβ hν hJ y)

theorem fieldMap_apply (w : Test) (r : Scale) (σ : SpinConfiguration N) :
    (fieldMap hβ hν hJ y w).val r σ = jointField β T (magnetization ν) y r w σ := rfl

theorem prod_apply {ι : Type} (s : Finset ι) (A : ι → tempered ν) (r : Scale)
    (σ : SpinConfiguration N) : (∏ i ∈ s, A i).val r σ = ∏ i ∈ s, (A i).val r σ := by
  let e : tempered ν →* ℝ :=
    { toFun := fun A => A.val r σ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact map_prod e A s

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
