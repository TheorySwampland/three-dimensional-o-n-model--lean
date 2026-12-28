module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Fluctuation

/-! To identify the scaling law at a single cluster point, it suffices
to know homogeneity off the diagonals and the exact response of the
reference variance. The latter fixes the possible two-point contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit FirstZero.Ball
open Selection.Separate (read Test)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem word_act (p : RealTest) (r : Spacing) {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (μ : FieldLaw 2) :
    RealWord (act p r μ) l f = (deviation p (pullLaw r μ))⁻¹ ^ n *
      RealWord μ l (Dilation.probe r ∘ f) := by
  have ht : Continuous (fun ω : Field 2 => ω.comp (Dilation.pull r)) :=
    ((Dilation.pull r).precomp ℝ).continuous
  unfold act Orbit.normalize RealWord
  rw [mixedMoment_map_smul]
  congr 1
  unfold mixedMoment pullLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map ht.measurable.aemeasurable
    (OrderedPhase.continuous_product _).aestronglyMeasurable]
  rfl

theorem read_act (p : RealTest) (r : Spacing) (i : Test) (μ : FieldLaw 2) :
    read i (act p r μ) = (deviation p (pullLaw r μ))⁻¹ ^ i.n *
      RealWord μ i.l (Dilation.probe r ∘ i.f) :=
  word_act p r i.l i.f μ

theorem scales_of_separated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    (hv : ∀ r : Spacing, (∫ ω, (ω (componentTest 0 (Dilation.probe r p))) ^ 2 ∂μ.toMeasure) =
      (r.val ^ (Δ - 3)) ^ 2)
    (hw : ∀ (r : Spacing) (i : Test), RealWord μ i.l (Dilation.probe r ∘ i.f) =
      (r.val ^ (Δ - 3)) ^ i.n * read i μ) :
    Scales μ Δ := by
  intro r
  have hd : deviation p (pullLaw r μ) = r.val ^ (Δ - 3) := by
    rw [deviation_pull, deviation, hv, Real.sqrt_sq (Real.rpow_nonneg r.property.le _)]
  have ha : act p r μ = μ := by
    refine Selection.Separate.eq hν hS hp (act_mem hν hS hp hμ r) hμ fun i => ?_
    rw [read_act, hd, hw, inv_pow, inv_mul_cancel_left₀
      (pow_ne_zero _ (Real.rpow_pos_of_pos r.property _).ne')]
  have he := map_normalize (deviation_pull_pos hp (cluster_unit hν hS hp hμ).1 r)
  rw [show Orbit.normalize p (pullLaw r μ) = μ from ha, hd] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
