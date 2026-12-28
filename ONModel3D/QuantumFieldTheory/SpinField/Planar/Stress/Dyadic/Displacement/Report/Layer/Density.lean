module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel
public import ONModel3D.StatisticalMechanics.Translation

/-! # Conditioning on all spins outside a finite window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V : Finset Site}

theorem density_pos (U : Finset Site) (σ : SpinConfiguration 2) :
    0 < density U σ := conditionalDensity_pos _ _ _ _

theorem continuous_density (U : Finset Site) : Continuous (density U) :=
  (continuous_conditionalDensity 2 U).comp
    ((continuous_const.prodMk continuous_id).prodMk (LayerBridge.Exterior.continuous_read U))

theorem continuous_log_density (U : Finset Site) :
    Continuous fun σ => Real.log (density U σ) :=
  (continuous_density U).log fun _ => (density_pos _ _).ne'

theorem read_own (U : Finset Site) (σ : SpinConfiguration 2) :
    fillRegion U σ (read U σ) = σ := by
  funext i
  simp [fillRegion, LayerBridge.Exterior.read]

theorem fill_read (U : Finset Site) (σ : SpinConfiguration 2) (ζ : Pattern 2 U) :
    read U (fillRegion U σ ζ) = ζ := by
  funext i
  simp [fillRegion, LayerBridge.Exterior.read]

theorem fill_of_subset (h : B ⊆ U) (σ : SpinConfiguration 2)
    (ξ : Pattern 2 B) (ζ : Pattern 2 U) :
    fillRegion U (fillRegion B σ ξ) ζ = fillRegion U σ ζ := by
  funext x
  by_cases hx : x ∈ U
  · simp [fillRegion, hx]
  · have hb : x ∉ B := fun he => hx (h he)
    simp [fillRegion, hx, hb]

theorem density_fill (U : Finset Site) (σ : SpinConfiguration 2) (ζ : Pattern 2 U) :
    density U (fillRegion U σ ζ) = conditionalDensity betaChi U σ ζ := by
  simp only [density, fill_read, conditionalDensity, weight_fill, fill_twice]

theorem update_fill (h : B ⊆ U) (σ : SpinConfiguration 2) (ξ : Pattern 2 B) :
    updateLaw betaChi U (fillRegion B σ ξ) = updateLaw betaChi U σ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let G : C(SpinConfiguration 2,ℝ) := ⟨F,F.continuous⟩
  change (∫ τ, G τ ∂(updateLaw betaChi U (fillRegion B σ ξ)).toMeasure) =
    ∫ τ, G τ ∂(updateLaw betaChi U σ).toMeasure
  rw [integral_updateLaw, integral_updateLaw]
  simp only [resample, finiteExpectation, weight_fill, fill_of_subset h]

theorem read_move (a : Site) (B : Finset Site) (σ : SpinConfiguration 2) :
    movePattern 2 a B (read B (shift a σ)) = read (move a B) σ := by
  funext i
  obtain ⟨j, rfl⟩ := (moveIndex a B).surjective i
  rw [movePattern_apply]
  rfl

theorem density_move (a : Site) (B : Finset Site) (σ : SpinConfiguration 2) :
    density (move a B) σ = density B (shift a σ) := by
  rw [density, density, conditionalDensity, conditionalDensity, ← read_move,
    weight_move, ← integral_movePattern a B]
  simp only [weight_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
