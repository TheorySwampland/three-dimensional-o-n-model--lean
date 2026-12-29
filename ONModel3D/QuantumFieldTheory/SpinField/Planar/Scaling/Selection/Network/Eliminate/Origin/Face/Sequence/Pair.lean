module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

/-! Pair a real exterior observable against its complex face vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face

open Filter MeasureTheory NonGaussian StatisticalMechanics Stress.Fixed CenterPlane
open Stiffness.Markov (level reindex integral_mul_condExp)
open Equator.Loop.Time.Light.Plane (Whole)
open Outside (turn turn_preserving turn_embedding turn_measurable)
open scoped InnerProductSpace ComplexInnerProductSpace

local notation "Ω" => SpinConfiguration 2

/-- Any complex representative of the turned plane test computes the
original real lattice pairing against the projected input. -/
theorem inner {ν : ProbabilityMeasure Ω} {h : ℕ} {X H : Observable}
    (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (hdep : DependsOn H (level 2 (h : ℤ)))
    {v : Whole ν}
    (hv : ⇑v.val =ᵐ[ν.toMeasure] fun σ =>
      (ν.toMeasure[X ∘ reindex (turn h) | Recovery.Plane.face] σ : ℂ))
    {w : Lp ℂ 2 ν.toMeasure}
    (hw : ⇑w =ᵐ[ν.toMeasure] fun σ => (H (reindex (turn h) σ) : ℂ)) :
    ⟪v.val, w⟫_ℂ = Complex.ofReal (∫ σ, X σ * H σ ∂ν.toMeasure) := by
  let k : Ω → Ω := reindex (turn h)
  let Y : Observable := X ∘ k
  let Z : Observable := H ∘ k
  let G : Observable := ν.toMeasure[Y | Recovery.Plane.face]
  have hk := turn_preserving hν h
  have hm : Measurable[Recovery.Plane.face] Z :=
    (measurable_observed hH.1 hdep).comp (turn_measurable h)
  have hp : (∫ σ, Y σ * Z σ ∂ν.toMeasure) = ∫ σ, G σ * Z σ ∂ν.toMeasure :=
    integral_mul_condExp (hk.integrable_comp_of_integrable (hX.integrable ν))
      hm.stronglyMeasurable (hk.integrable_comp_of_integrable ((hX.mul hH).integrable ν))
  calc
    _ = Complex.ofReal (∫ σ, G σ * Z σ ∂ν.toMeasure) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hv, hw] with σ hσ hσ'
      rw [hσ, hσ', RCLike.inner_apply', Complex.conj_ofReal,
        Complex.ofReal_mul]
      rfl
    _ = Complex.ofReal (∫ σ, Y σ * Z σ ∂ν.toMeasure) := congrArg Complex.ofReal hp.symm
    _ = _ := congrArg Complex.ofReal
      (hk.integral_comp (turn_embedding h) (fun σ => X σ * H σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Face
