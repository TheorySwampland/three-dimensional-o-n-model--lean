module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallMotion
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
import all ONModel3D.StatisticalMechanics.CenterPlane.BoxMirror

/-!
# Cubic symmetry of the finite prediction law

Average the energies for two opposite exterior spins to remove all crossing
terms. Reindex the remaining finite-volume integral under a signed permutation.
The fixed exterior filling in `freeCube` is spatially constant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian StatisticalMechanics MeasureTheory
open OrderedPhase.Wall

theorem free_expectation_comp {N : ℕ+} {Λ : Finset Site} {θ : Site → Site}
    (β : ℝ) (s : Spin N) (hb : MapsBonds θ) (hi : Function.Bijective θ) (hs : Stable θ Λ)
    (F : SpinConfiguration N → ℝ) :
    finiteExpectation β Λ 0 (fun ω => F (fill s Λ ω ∘ θ)) =
      finiteExpectation β Λ 0 (fun ω => F (fill s Λ ω)) := by
  rw [finiteExpectation, finiteExpectation]
  dsimp only
  congr 1
  refine Eq.trans ?_ (PhaseDiagram.integral_spinProduct_reindex (restrictSite hi hs)
    (fun ω : Pattern N Λ => F (fill s Λ ω) * ONModel3D.weight β Λ 0 ω))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [fill_comp, CenterPlane.weight_energy s, CenterPlane.weight_energy s,
    energy_comp s hb hi hs, energy_comp _ hb hi hs]

private theorem free_volume_preserving {N : ℕ+} {Λ : Finset Site} {θ : Site → Site}
    (β : ℝ) (s : Spin N) (hb : MapsBonds θ) (hi : Function.Bijective θ) (hs : Stable θ Λ) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ)
      (volumeLaw β Λ 0 (fun _ => s)).toMeasure (volumeLaw β Λ 0 (fun _ => s)).toMeasure := by
  have hc : Continuous (fun σ : SpinConfiguration N => σ ∘ θ) :=
    continuous_pi fun x => continuous_apply (θ x)
  refine ⟨hc.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_⟩
  rw [integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  let G : C(SpinConfiguration N, ℝ) :=
    ⟨fun σ => F (σ ∘ θ), F.continuous.comp hc⟩
  change (∫ σ, G σ ∂(volumeLaw β Λ 0 (fun _ => s)).toMeasure) =
    ∫ σ, F.toContinuousMap σ ∂(volumeLaw β Λ 0 (fun _ => s)).toMeasure
  rw [integral_volumeLaw, integral_volumeLaw]
  exact free_expectation_comp β s hb hi hs F

theorem freeCube_cubic (n : ℕ) : HasCubicSymmetry (freeCube n) := by
  intro π ε hε
  exact free_volume_preserving betaChi (exterior 0 0) (signedPermutation_mapsBonds π ε hε)
    (signedPermutation_bijective π ε hε) (signedPermutation_stable π ε hε (4 * n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
