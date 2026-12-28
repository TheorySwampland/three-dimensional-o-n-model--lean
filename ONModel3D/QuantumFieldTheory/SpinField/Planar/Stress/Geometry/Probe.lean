module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Limit
public import StressTensor.Charge.Window
public import StressTensor.Charge.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal

/-! Restrict the vector-valued Ward identity to two scalar probes of prescribed
colors. These probes match the test functions of the dilation measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry.Probe

open Filter MeasureTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
  (IsCompactFamily IsTensorTest divergence IsSeparated)
local notation "scalarWard" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.wardTest
local notation "scalarStrain" => QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.strain

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {μ : FieldLaw 2} {T : Insertion}

def pole (i : Fin 2) : SpinSpace 2 := EuclideanSpace.single i (1 : ℝ)

def spin (i : Fin 2) (a : RealTest) : SpinTest 2 := componentTest (N := 2) i a

theorem spin_apply (i : Fin 2) (a : RealTest) (x : Point 2) :
    spin i a x = a x • pole i := rfl

/-- Scalar component tests are supported in the original scalar support. -/
theorem component_support (i : Fin 2) (a : RealTest) :
    tsupport ⇑(spin i a) ⊆ tsupport ⇑a := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  exact hx (by rw [spin_apply, image_eq_zero_of_notMem_tsupport h, zero_smul])

theorem component_compact (i : Fin 2) {a : RealTest} (ha : HasCompactSupport ⇑a) :
    HasCompactSupport ⇑(spin i a) :=
  ha.of_isClosed_subset (isClosed_tsupport _) (component_support i a)

theorem strain_eq (v : Fin 3 → RealTest) : scalarStrain v = strain v := by
  funext z
  ext i j
  simp only [QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.strain, strain,
    Matrix.of_apply, StressTensor.Ward.partial_apply]

theorem scalarWard_apply (Δ : ℝ) (v : Fin 3 → RealTest) (a : RealTest) (x : Point 2) :
    scalarWard Δ v a x = ((Δ / 3 - 1) * (strain v x).trace) * a x -
      fderiv ℝ a x (fun i => v i x) := by
  have hf (i : Fin 3) : fderiv ℝ (fun y => v i y * a y) x (Pi.single i 1) =
      v i x • fderiv ℝ a x (Pi.single i 1) + a x * fderiv ℝ (v i) x (Pi.single i 1) := by
    have h := congrArg (fun L : Point 2 →L[ℝ] ℝ => L (Pi.single i 1))
      (((v i).hasFDerivAt x).mul (a.hasFDerivAt x)).fderiv
    exact h
  have hd : divergence v x = (strain v x).trace := by
    rw [← StressTensor.Ward.trace_strain, strain_eq]
  have hs : (∑ i, fderiv ℝ (v i) x (Pi.single i 1)) = (strain v x).trace := by
    rw [trace_strain, wardDivergence, sum_apply]
    simp only [wardPartial_apply]
  rw [StressTensor.Charge.Window.ward_apply, hd]
  simp only [hf, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  rw [ward_directional (fderiv ℝ a x) (fun i => v i x)]
  ring

theorem ward_component (Δ : ℝ) (v : Fin 3 → RealTest) (i : Fin 2) (a : RealTest) :
    wardTest Δ v (spin i a) = spin i (scalarWard Δ v a) := by
  apply SchwartzMap.ext
  intro x
  have hd : fderiv ℝ ⇑(spin i a) x =
      (fderiv ℝ a x).smulRight (pole i) :=
    ((a.hasFDerivAt x).smul_const (pole i)).fderiv
  rw [wardTest_apply, hd, ContinuousLinearMap.smulRight_apply, spin_apply,
    spin_apply, scalarWard_apply, sub_smul, smul_smul]

theorem spin_component (i : Fin 2) (a : RealTest) (x : Point 2) (j : Fin 2) :
    spin i a x j = if j = i then a x else 0 := by
  change ((a x • EuclideanSpace.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) j = _
  by_cases he : j = i
  · subst j
    simp
  · simp [he]

theorem compact_pair (i j : Fin 2) {a b : RealTest} (hab : IsCompactFamily ![a, b]) :
    ∀ d, HasCompactSupport ⇑(![spin i a, spin j b] d) := by
  intro d
  fin_cases d
  · exact component_compact i (a := a) (hab 0)
  · exact component_compact j (a := b) (hab 1)

/-- Pure trace terms cancel at each positive splitting width, including
on overlapping windows. The scalar ρ need not itself be a Schwartz test. -/
theorem discard_scalar (hi : IsStressInsertion G Δ B T) {m : ℕ} {f : Fin m → SpinTest 2}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) {A H : Point 2 → Tensor}
    (hA : IsWindow A) (hH : IsWindow H) {ρ : Point 2 → ℝ}
    (he : ∀ u, A u = H u + ρ u • (1 : Tensor)) : T m f A = T m f H := by
  rw [hi.eq_splitInsertion hf hA, hi.eq_splitInsertion hf hH]
  simp only [splitInsertion, splitDensity, spinTestDensity, he, splitStress_add,
    splitStress_smul, splitStress_one, mul_zero, add_zero]

theorem ward_pair (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T) (i j : Fin 2)
    {a b : RealTest} (hab : IsCompactFamily ![a, b])
    {v : Fin 3 → RealTest} (hv : IsCompactFamily v) {H : Point 2 → Tensor}
    (hH : IsTensorTest H) {ρ : Point 2 → ℝ}
    (he : ∀ u, scalarStrain v u = H u + ρ u • (1 : Tensor)) (hb : scalarWard Δ v b = 0) :
    T 2 ![spin i a, spin j b] H = mixedMoment μ ![spin i (scalarWard Δ v a), spin j b] := by
  have hf := compact_pair i j hab
  rw [← discard_scalar hi hf (strain_isWindow hv) hH (ρ := ρ) (by rw [← strain_eq]; exact he),
    ward_iff_response.mp hw 2 _ hf v hv, wardResponse, Fin.sum_univ_two]
  have h0 : Function.update ![spin i a, spin j b] 0 (wardTest Δ v (![spin i a, spin j b] 0)) =
      ![spin i (scalarWard Δ v a), spin j b] := by
    funext d
    fin_cases d <;> simp [ward_component]
  have h1 : Function.update ![spin i a, spin j b] 1 (wardTest Δ v (![spin i a, spin j b] 1)) =
      ![spin i a, 0] := by
    have hz : spin j (0 : RealTest) = 0 := by
      apply SchwartzMap.ext
      intro x
      simp [spin_apply]
    funext d
    fin_cases d <;> simp [ward_component, hb, hz]
  rw [h0, h1]
  simp [mixedMoment, Fin.prod_univ_two]

/-- Scalar covariance expressed directly in the ordered vector probes. -/
theorem mixed_pair (hu : UnitCovariance μ Δ) (i j : Fin 2) (a b : RealTest) :
    mixedMoment μ ![spin i a, spin j b] =
      if i = j then
        ∫ z : Config 2 2, radius (z 0 - z 1) ^ (-2 * Δ) * (a (z 0) * b (z 1))
      else 0 := by
  have h := (hu i j a b).2.2
  unfold mixedMoment
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∫ ω, ω (componentTest (N := 2) i a) * ω (componentTest (N := 2) j b) ∂μ.toMeasure) = _
  rw [h]
  by_cases he : i = j
  · simp only [ite_eq_left he, Geometry.interaction_radius, mul_assoc]
    exact (volume_preserving_finTwoArrow (Point 2)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding _
      |>.symm
  · simp [he]

open StressTensor.Charge (e jac response probes pair_integral)

/-- The common change of variables on the two-spin side retains the
Kronecker delta for the two real spin labels. -/
theorem response_eq (hu : UnitCovariance μ Δ) (i j : Fin 2)
    {a b : RealTest} {t : ℝ} {f F : Point 2 → ℝ} (ha : ∀ x, a (t ^ 2 • x) = F x)
    (hb : ∀ y, b (e + t ^ 2 • y) = f y) :
    jac t * mixedMoment μ ![spin i a, spin j b] =
      (if i = j then (1 : ℝ) else 0) * ∫ q, response Δ f F t q := by
  rw [mixed_pair hu]
  by_cases he : i = j
  · rw [ite_eq_left he, ite_eq_left he, one_mul, ← pair_integral]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [response, probes, Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb]
    rfl
  · rw [ite_eq_right he, ite_eq_right he, mul_zero, zero_mul]

end Geometry.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
