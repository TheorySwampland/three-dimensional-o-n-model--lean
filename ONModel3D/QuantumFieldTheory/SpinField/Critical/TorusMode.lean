module

public import ONModel3D.StatisticalMechanics.Cylinder
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Characters of the dual lattice. Haar measure is normalized in
each coordinate. All trigonometric moments determine a finite law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus
open scoped ComplexConjugate Topology

abbrev FrequencyTorus := UnitAddTorus (Fin 3)

abbrev torusHaar (d : Type) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

variable {d : Type} [Fintype d]

open scoped Classical in
theorem integral_mode_pair (x y : d → ℤ) :
    (∫ p, mFourier x p * conj (mFourier y p) ∂torusHaar d) =
      if y = x then 1 else 0 := by
  classical
  simpa only [mFourierLp,ContinuousMap.inner_toLp] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier) y x

theorem norm_mode (x : d → ℤ) (p : UnitAddTorus d) : ‖mFourier x p‖ = 1 := by
  simp only [mFourier,fourier_apply,ContinuousMap.coe_mk,norm_prod,Circle.norm_coe,
    Finset.prod_const_one]

theorem mode_dense (d : Type) [Fintype d] :
    Dense (Submodule.span ℂ (Set.range (mFourier (d := d))) : Set C(UnitAddTorus d,ℂ)) := by
  intro f
  change f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure
  rw [span_mFourier_closure_eq_top]
  exact Submodule.mem_top

private def modeIntegral (μ : Measure (UnitAddTorus d)) [IsFiniteMeasure μ] :
    C(UnitAddTorus d,ℂ) →L[ℂ] ℂ := by
  let l : C(UnitAddTorus d,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ p, f p ∂μ
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    map_smul' := fun c f => integral_smul c f }
  refine l.mkContinuous (μ.real Set.univ) fun f => ?_
  exact (norm_integral_le_of_norm_le_const
    (Eventually.of_forall fun p => f.norm_coe_le_norm p)).trans_eq (mul_comm _ _)

theorem measure_eq_of_modes {μ ρ : Measure (UnitAddTorus d)} [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : ∀ x : d → ℤ, (∫ p, mFourier x p ∂μ) = ∫ p, mFourier x p ∂ρ) : μ = ρ := by
  have he : modeIntegral μ = modeIntegral ρ :=
    ContinuousLinearMap.ext_on (mode_dense d) (by rintro _ ⟨x,rfl⟩; exact h x)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(UnitAddTorus d,ℂ) := ⟨fun p => (f p : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have hg : (∫ p, (f p : ℂ) ∂μ) = ∫ p, (f p : ℂ) ∂ρ := DFunLike.congr_fun he g
  simpa only [integral_complex_ofReal,Complex.ofReal_inj] using hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
