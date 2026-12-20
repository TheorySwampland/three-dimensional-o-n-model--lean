module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
public import ONModel3D.StatisticalMechanics.Ising.Critical
public import ONModel3D.StatisticalMechanics.Ising.Free
public import IsingI.Definition
import IsingI.Universal
import NonzeroQFT.Magnetization

/-! The one-component law in the scalar coordinates of Ising I. The mesh,
normalization and limiting law in A₂ are those of the vector problem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent

open MeasureTheory Filter StatisticalMechanics.Ising
open QFTModel.Ising3D (NormalizationFactor TemperedField rawMagnetization
  rescaledFieldLaw spinValue)
open QFTModel.Ising3D.QuantumFieldTheory (IsNonzeroLaw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isMagnetizationAtMesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}
  {z : Spacing → Spacing} {F : Spacing → SpinConfiguration 1 → Field 1}
  {μ : FieldLaw 1} {a : ℕ → Spacing}

/-- Decode the given spin law at the same critical inverse temperature. -/
def scalarState (hf : IsFreeBoundaryState (criticalBeta 1) ν) : QFTModel.Ising3D.CriticalState :=
  ⟨lawEquiv ν, by rw [criticalBeta_one] at hf; exact boolean_of_free hf⟩

/-- The value outside the positive half-line never enters a mesh. -/
def scalarUnit (z : Spacing → Spacing) (r : ℝ) : NormalizationFactor :=
  if h : 0 < r then ⟨(z ⟨r,h⟩).val, (z ⟨r,h⟩).property⟩ else ⟨1,one_pos⟩

def scalarLaw (μ : FieldLaw 1) : QFTModel.Ising3D.FieldLaw :=
  μ.map (component 0)

theorem scalar_nonzero (hne : μ.toMeasure ≠ Measure.dirac 0) : IsNonzeroLaw (scalarLaw μ) := by
  intro h
  let hc : TemperedField →L[ℝ] Field 1 := (projectTest (N := 1) 0).precomp ℝ
  have hi : hc ∘ component (N := 1) 0 = id := by
    funext ω
    ext f
    have ht := sum_component_project f
    change ∑ i : Fin 1, componentTest (N := 1) i (projectTest (N := 1) i f) = f at ht
    rw [Fin.sum_univ_one] at ht
    change ω (componentTest 0 (projectTest 0 f)) = ω f
    exact congrArg ω ht
  apply hne
  have he := congrArg (Measure.map hc) h
  rw [scalarLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hc.continuous.measurable (component 0).continuous.measurable, hi,
    Measure.map_id, Measure.map_dirac, map_zero] at he
  exact he

theorem component_lattice (hF : IsLatticeField z F) (b : Spacing) (σ : SpinConfiguration 1) :
    component 0 (F b σ) = (scalarUnit z b.val).val • rawMagnetization b.val (configEquiv.symm σ) := by
  ext f
  have h := hasSum_apply ((isMagnetizationAtMesh b.property).1 (configEquiv.symm σ)) f
  refine ((hF b).2 σ (componentTest 0 f)).unique ((h.mul_left (scalarUnit z b.val).val).congr_fun ?_)
  intro x
  rw [inner_componentTest]
  change _ = (scalarUnit z b.val).val * (b.val ^ 3 * spinValue (configEquiv.symm σ) x *
    f (fun i => b.val * (x i : ℝ)))
  have hz : (scalarUnit z b.val).val = (z b).val := by
    unfold scalarUnit
    rw [dite_eq_left (show 0 < b.val from b.property)]
  rw [hz, spinValue, coordinate_decode]
  ring

theorem scalar_lattice (hf : IsFreeBoundaryState (criticalBeta 1) ν)
    (hF : IsLatticeField z F) (b : Spacing) :
    scalarLaw (ν.map (F b)) = rescaledFieldLaw (scalarState hf) b.val (scalarUnit z b.val) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hm : QFTModel.Ising3D.IsMagnetizationAtMesh b.val := isMagnetizationAtMesh b.property
  change ((ν.map (F b)).map (component 0)).toMeasure =
    ((ν.map configEquiv.symm).map (fun σ => (scalarUnit z b.val).val • rawMagnetization b.val σ)).toMeasure
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (component 0).continuous.measurable (hF b).1,
    Measure.map_map (hm.measurable_smul _) continuous_decode.measurable]
  exact congrArg (fun g => Measure.map g ν.toMeasure) (funext (component_lattice hF b))

/-- Ising I, A₂, with the very same weak limit. No second extraction. -/
theorem scalar_reconstruction (hf : IsFreeBoundaryState (criticalBeta 1) ν)
    (hF : IsLatticeField z F) (ha : Vanishing a)
    (hw : Tendsto (fun j => ν.map (F (a j))) atTop (𝓝 μ)) (hne : μ.toMeasure ≠ Measure.dirac 0) :
    ∃ R, IsingI.FieldLimit (scalarState hf) (fun j => (a j).val) (scalarUnit z) (scalarLaw μ) R := by
  apply IsingI.every_subsequential_limit_is_qft _ _ _ _ ⟨fun j => (a j).property,ha⟩ _ (scalar_nonzero hne)
  refine ⟨Eventually.of_forall fun j => isMagnetizationAtMesh (a j).property, ?_⟩
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw
    (component (N := 1) 0).continuous).congr' (Eventually.of_forall fun j => scalar_lattice hf hF (a j))

/-- Restrict the positive-time test of the existing reconstruction to
the sole coordinate of the vector field. -/
theorem reflected_of_scalar (hf : IsFreeBoundaryState (criticalBeta 1) ν)
    (hF : IsLatticeField z F) (ha : Vanishing a)
    (hw : Tendsto (fun j => ν.map (F (a j))) atTop (𝓝 μ)) (hne : μ.toMeasure ≠ Measure.dirac 0) :
    ∃ f : RealTest, HasCompactSupport (f : QFTInfra.Foundation.Point 2 → ℝ) ∧
      tsupport (f : QFTInfra.Foundation.Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
      ∀ i : Fin (1 : ℕ+), 0 < ∫ ω,
        ω (componentTest i (Ising3D.QuantumFieldTheory.reflectTest f)) *
          ω (componentTest i f) ∂μ.toMeasure := by
  obtain ⟨R,hR⟩ := scalar_reconstruction hf hF ha hw hne
  obtain ⟨f,hc,ht,hp⟩ := hR.reconstruction.1
  refine ⟨f,hc,ht,fun i => ?_⟩
  rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
  have htst : Continuous (fun ω : TemperedField =>
      ω (Ising3D.QuantumFieldTheory.reflectTest f) * ω f) :=
    (continuous_eval_const _).mul (continuous_eval_const _)
  rw [scalarLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (component (N := 1) 0).continuous.measurable.aemeasurable htst.aestronglyMeasurable] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.OneComponent
end
