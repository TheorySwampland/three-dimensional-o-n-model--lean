module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Definition

/-! Positive continuous densities for deleting and restoring bonds at an
arbitrary coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {D E : Finset LatticeBond} {A : Finset Site}

/-- The factor before normalization, integrated in the spin law. -/
def mass (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond) : ℝ :=
  ∫ σ, tilt β D σ ∂ν.toMeasure

theorem tilt_pos (D : Finset LatticeBond) (σ : SpinConfiguration 2) : 0 < tilt β D σ :=
  Real.exp_pos _

theorem continuous_tilt (D : Finset LatticeBond) : Continuous (tilt β D) :=
  (bondTilt 2 D (fun _ => β)).continuous

theorem continuous_mass (D : Finset LatticeBond) : Continuous (fun ν => mass β ν D) :=
  ProbabilityMeasure.continuous_integral_continuousMap (bondTilt 2 D (fun _ => β))

theorem mass_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond) :
    0 < mass β ν D :=
  integral_exp_pos ((continuous_tilt D).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem tilt_union (hd : Disjoint D E) (σ : SpinConfiguration 2) :
    tilt β (D ∪ E) σ = tilt β D σ * tilt β E σ := by
  simp only [tilt, bondTilt_apply, Finset.sum_union hd, neg_add, Real.exp_add]

@[simp] theorem tilt_empty (σ : SpinConfiguration 2) : tilt β ∅ σ = 1 := by
  simp [tilt, bondTilt_apply]

@[simp] theorem mass_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) : mass β ν ∅ = 1 := by
  simp [mass]

theorem tilt_depends (h : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) :
    DependsOn (tilt β D) (A : Set Site) := by
  intro σ τ he
  simp only [tilt, bondTilt_apply]
  refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun e he' => ?_))
  rw [bondValue_apply, bondValue_apply, he _ (h e he').1, he _ (h e he').2]

theorem factor_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond)
    (σ : SpinConfiguration 2) : 0 < factor β ν D σ :=
  div_pos (tilt_pos _ _) (mass_pos _ _)

theorem continuous_factor (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D : Finset LatticeBond) : Continuous (factor β ν D) :=
  (continuous_tilt D).div_const _

theorem factor_depends (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A) :
    DependsOn (factor β ν D) (A : Set Site) :=
  fun _ _ he => congrArg (· / mass β ν D) (tilt_depends h he)

theorem integral_factor (ν : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset LatticeBond) :
    (∫ σ, factor β ν D σ ∂ν.toMeasure) = 1 := by
  unfold factor
  rw [integral_div]
  exact div_self (mass_pos ν D).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
