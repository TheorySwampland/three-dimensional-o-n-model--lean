module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-!
# Signed permutations of the two real components

The same isometry acts on continuum test windows and on the lattice
spins, with the inverse isometry acting on the other side of the pairing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

namespace Color

open Critical.AxialComparison (bySign)

def coeff (s : Fin 2 → Bool) (i : Fin 2) : ℝ := direction (s i)

theorem coeff_sq (s : Fin 2 → Bool) (i : Fin 2) : coeff s i ^ 2 = 1 := by
  unfold coeff
  cases s i <;> norm_num [direction]

/-- Change each component's sign and then permute the two components. -/
def action (e : Equiv.Perm (Fin (2 : ℕ+))) (s : Fin (2 : ℕ+) → Bool) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin (2 : ℕ+) => bySign (s i))).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)

theorem action_single (e : Equiv.Perm (Fin (2 : ℕ+))) (s : Fin (2 : ℕ+) → Bool) (i : Fin (2 : ℕ+)) :
    action e s (EuclideanSpace.single i 1) = coeff s i • EuclideanSpace.single (e i) 1 := by
  let V : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k => bySign (s k)
  have hv : V (EuclideanSpace.single i 1) = coeff s i • EuclideanSpace.single i 1 := by
    ext j
    change bySign (s j) (EuclideanSpace.single i (1 : ℝ) j) =
      coeff s i * EuclideanSpace.single i (1 : ℝ) j
    by_cases hj : j = i
    · subst j
      unfold coeff
      cases s i <;> simp [bySign, direction]
    · have hz : EuclideanSpace.single i (1 : ℝ) j = 0 := PiLp.single_eq_of_ne 2 hj _
      rw [hz, map_zero, mul_zero]
  change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (V _) = _
  rw [hv, map_smul, EuclideanSpace.piLpCongrLeft_single]

theorem action_symm_apply (e : Equiv.Perm (Fin (2 : ℕ+))) (s : Fin (2 : ℕ+) → Bool)
    (v : SpinSpace 2) (i : Fin (2 : ℕ+)) : (action e s).symm v i = coeff s i * v (e i) := by
  have hv (w : SpinSpace 2) (k : Fin (2 : ℕ+)) :
      inner ℝ (EuclideanSpace.single k (1 : ℝ)) w = w k := by
    simpa only [map_one, one_mul] using! EuclideanSpace.inner_single_left k (1 : ℝ) w
  rw [← hv, ← LinearIsometryEquiv.inner_map_eq_flip, action_single, real_inner_smul_left, hv]

variable {μ : FieldLaw 2} {n : ℕ}

theorem moment (ho : OrthogonalLaw μ) (e : Equiv.Perm (Fin (2 : ℕ+))) (s : Fin (2 : ℕ+) → Bool)
    (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) :
    mixedMoment μ (fun i => componentTest (N := 2) (l i) (f i)) =
      (∏ i, coeff s (l i)) * mixedMoment μ (fun i => componentTest (N := 2) (e (l i)) (f i)) := by
  let U := action e s
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  have he (k : Fin (2 : ℕ+)) (p : RealTest) :
      R (componentTest (N := 2) k p) = coeff s k • componentTest (N := 2) (e k) p := by
    apply SchwartzMap.ext
    intro x
    rw [smul_apply, componentTest_apply]
    have hr (g : SpinTest 2) : R g x = action e s (g x) := rfl
    rw [hr, componentTest_apply, map_smul, action_single, smul_comm]
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hmap : μ.map (fun ω => ω.comp R) = μ := ho U
  have hc : Continuous (fun ω : Field 2 => ∏ i, ω (componentTest (N := 2) (l i) (f i))) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  unfold mixedMoment
  conv_lhs => rw [← hmap, ProbabilityMeasure.toMeasure_map,
    integral_map hR.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [ContinuousLinearMap.comp_apply, he, map_smul, smul_eq_mul,
    Finset.prod_mul_distrib, integral_const_mul]

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
