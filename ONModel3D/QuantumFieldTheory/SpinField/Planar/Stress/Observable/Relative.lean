module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Support
import Mathlib.Topology.Instances.Matrix

/-!
# The signed density relative to a resampled finite marginal

Strict positivity of the Gibbs marginal gives a continuous quotient.
The quotient is local on the chosen finite set, which may be a wall
with all interior sites omitted.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics MeasureTheory

variable {Λ : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {X U : Observable} {L : Observable → Tensor} {c : Part} {δ : ℝ}

namespace SignedWindow

/-- A tensor density relative to a finite marginal, evaluated on a full configuration. -/
def relative (L : Observable → Tensor) (Λ : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (σ : SpinConfiguration 2) : Tensor :=
  (windowDensity 2 Λ (betaChi, μ) (Λ.restrict σ))⁻¹ • density L Λ (Λ.restrict σ)

theorem relative_support (L : Observable → Tensor) (Λ : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    DependsOn (relative L Λ μ) (Λ : Set Site) := by
  intro σ τ he
  have hh : Λ.restrict σ = Λ.restrict τ := funext fun x => he x.val x.property
  rw [relative, relative, hh]

theorem relative_entry (L : Observable → Tensor) (Λ : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (i j : Fin 3) :
    DependsOn (fun σ => relative L Λ μ σ i j) (Λ : Set Site) :=
  fun _ _ e => congrArg (fun T : Tensor => T i j) (relative_support L Λ μ e)

end SignedWindow

namespace IsCylinderDual

open SignedWindow

theorem relative_value (h : IsCylinderDual c U L) (σ : SpinConfiguration 2) :
    ∃ X : Observable, IsCylinderProbe X ∧ relative L Λ μ σ = L X := by
  let F := observe (kernel Λ (Λ.restrict σ))
  let a := (windowDensity 2 Λ (betaChi, μ) (Λ.restrict σ))⁻¹
  have hf : IsCylinderProbe F := observe_cylinder _
  exact ⟨a • F, hf.smul _, (h.map_smul hf a).symm⟩

theorem continuous_relative (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (Λ : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    Continuous (relative L Λ μ) := by
  have hr : Continuous (Λ.restrict (π := fun _ => Spin 2)) :=
    continuous_pi fun _ => continuous_apply _
  have hd : Continuous (density L Λ) := continuous_matrix (h.continuous_density hb Λ)
  exact (((windowDensity 2 Λ (betaChi, μ)).continuous.comp hr).inv₀
    (fun _ => (windowDensity_pos ..).ne')).smul (hd.comp hr)

theorem relative_represents (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (hμ : ResamplesWindow betaChi Λ μ) (hX : IsCylinderProbe X)
    (hx : DependsOn X (Λ : Set Site)) (i j : Fin 3) :
    L X i j = ∫ σ, relative L Λ μ σ i j * X σ ∂μ.toMeasure := by
  let F := fun η : Pattern 2 Λ => X (fillRegion Λ (exterior 0) η)
  let G := fun η : Pattern 2 Λ =>
    (windowDensity 2 Λ (betaChi, μ) η)⁻¹ * density L Λ η i j
  have hf : Measurable F := hX.1.1.comp (continuous_fill _ _).measurable
  have hg : Measurable G := (windowDensity 2 Λ (betaChi, μ)).continuous.measurable.inv.mul
    (h.continuous_density hb Λ i j).measurable
  have he (σ : SpinConfiguration 2) : X σ = F (Λ.restrict σ) :=
    hx fun u hu => by simp [fillRegion, show u ∈ Λ from hu]
  rw [h.density_represents hb hX hx i j]
  conv_rhs => simp only [he]
  refine Eq.trans ?_ (integral_window hμ (F := fun η => G η * F η) (hg.mul hf)).symm
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only [G, F]
  conv_rhs => rw [mul_comm, ← mul_assoc, mul_inv_cancel_left₀ (windowDensity_pos ..).ne']
  exact mul_comm _ _

end IsCylinderDual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
