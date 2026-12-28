module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Result

/-! The free state is at the susceptibility threshold. Its unscaled lattice
field includes the cell volume. Weak limits in competing units retain
all mixed moments along their original sequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory

open Critical Critical.Interaction NonGaussian Scaling MeasureTheory Filter
open QFTInfra.Field.CorrelationFunction
open scoped Topology

theorem raw_input : 0 < betaChi ∧
    ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily),
      IsFreeBoundaryState betaChi ν ∧ IsRawField S := by
  obtain ⟨ν, _, _, _, _, _, hβ, hν, _⟩ := exists_non_gaussian_xy_limit
  obtain ⟨S, hS, _⟩ := exists_unique_latticeField 2 (fun _ => ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩)
  exact ⟨hβ, ν, S, hν, hS⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem probe_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (p : RealTest) (hp : p ≠ 0) :
    HasFullLimit ν S ↔ ∃ μ, clusterLaws ν S p = {μ} :=
  (full_limit_iff ν S hν hS p hp).2.2.2.1

theorem probe_from_conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (p : RealTest) (hp : p ≠ 0) : ∃ η, clusterLaws ν S p = {η} :=
  (probe_iff hν hS p hp).mp (h.has_full_limit p hp)

theorem competitor_all_moments (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) (w : Spacing → Spacing) (a : ℕ → Spacing) (η : FieldLaw 2)
    (ha : Vanishing a) (hw : Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η))
    (hn : η.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    HasFieldLimit atTop (fun j => law ν S w (a j)) η := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ :=
    scaling_of_full_limit ν S hν hS plateau plateau_ne_zero hf
  obtain ⟨_, _, _, hm, _⟩ := hc w a η ha hw hn
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory
