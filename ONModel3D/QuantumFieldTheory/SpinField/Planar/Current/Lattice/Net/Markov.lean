module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift

/-!
# Averaging inside cubes seen from outside

A state that is invariant under resampling of a region gives the same
pairing with every integrable function of the outside. For a product of
functions of separated cubes, all factors can be averaged at once.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open scoped Topology ENNReal

variable {ν P : ProbabilityMeasure (SpinConfiguration 2)} {Λ D : Finset Site} {m r : ℕ}
  {X Z : Observable} {p : Fin m → Site}

/-- Resampling of the region Λ preserves the state. -/
def Preserved (P : ProbabilityMeasure (SpinConfiguration 2)) (Λ : Finset Site) : Prop :=
  specification 2 betaChi Λ ∘ₘ P.toMeasure = P.toMeasure

theorem free_preserved (h : neighborhood Λ ⊆ D) : Preserved (freeLaw D) Λ := by
  let μ : ProbabilityMeasure (SpinConfiguration 2) :=
    ⟨specification 2 betaChi Λ ∘ₘ (freeLaw D).toMeasure, inferInstance⟩
  suffices μ = freeLaw D from congrArg ProbabilityMeasure.toMeasure this
  apply ext_of_observe
  intro S F
  have hi : Integrable (observe F) (specification 2 betaChi Λ ∘ₘ (freeLaw D).toMeasure) :=
    (observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_specification _ _ _ hi).trans ?_
  simp only [integral_updateLaw]
  exact (integral_resample_of_interior betaChi h 0 (exterior 0) (observe F)).symm

theorem state_preserved (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site) :
    Preserved ν Λ := (gibbs_iff_specification betaChi ν).mp (free_isGibbs hν) Λ

/-- An outside function can be integrated against the average. -/
theorem average_mul (hP : Preserved P Λ) (hX : IsBoundedObservable X) (hZ : Measurable Z)
    (hi : Integrable Z P.toMeasure) (he : DependsOn Z {x | x ∉ Λ}) :
    (∫ σ, gibbsAverage Λ X σ * Z σ ∂P.toMeasure) = ∫ σ, X σ * Z σ ∂P.toMeasure := by
  have hXZ : Integrable (fun σ => X σ * Z σ) P.toMeasure := by
    obtain ⟨M, hM⟩ := hX.2
    exact hi.bdd_mul hX.1.aestronglyMeasurable (.of_forall hM)
  have hi' : Integrable (fun σ => X σ * Z σ) (specification 2 betaChi Λ ∘ₘ P.toMeasure) := by
    rwa [show specification 2 betaChi Λ ∘ₘ P.toMeasure = P.toMeasure from hP]
  have h := integral_specification betaChi Λ P hi'
  rw [show specification 2 betaChi Λ ∘ₘ P.toMeasure = P.toMeasure from hP] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change _ = gibbsAverage Λ (fun τ => X τ * Z τ) σ
  have hz (η : Pattern 2 Λ) : Z (fillRegion Λ σ η) = Z σ :=
    he fun x hx => dite_eq_right hx
  have hf := gibbsAverage_finite (X := fun τ => X τ * Z τ) (hX.1.mul hZ) Λ σ
  dsimp only
  rw [gibbsAverage_finite hX.1, hf]
  simp only [← integral_patternLaw, hz, integral_mul_const]

/-- The centers of cubes of radius r at distance nine. -/
def Spread (p : Fin m → Site) (r : ℕ) : Prop := ∀ i j, i ≠ j → 9 * (r : ℝ) ≤ dist (p i) (p j)

/-- The outside of all double cubes. -/
def beyond (p : Fin m → Site) (r : ℕ) : Set Site := {x | ∀ i, x - p i ∉ box (2 * r - 1)}

theorem shift_average (hX : Measurable X) (x : Site) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    gibbsAverage Λ X (shift x σ) = gibbsAverage (move x Λ) (fun τ => X (shift x τ)) σ :=
  congrFun (gibbsAverage_shift hX x Λ) σ

/-- One moved function averaged against an integrable outside. -/
theorem moved_average (hν : IsFreeBoundaryState betaChi ν) (x : Site) (Λ : Finset Site)
    (hX : IsBoundedObservable X) (hZ : Measurable Z) (hi : Integrable Z ν.toMeasure)
    (he : DependsOn Z {u | u - x ∉ Λ}) :
    (∫ σ, gibbsAverage Λ X (shift x σ) * Z σ ∂ν.toMeasure) =
      ∫ σ, X (shift x σ) * Z σ ∂ν.toMeasure := by
  simp only [shift_average hX.1]
  have hX' : IsBoundedObservable fun σ => X (shift x σ) := by
    obtain ⟨h, M, hM⟩ := hX
    exact ⟨h.comp (continuous_shift _).measurable, M, fun _ => hM _⟩
  refine average_mul (state_preserved hν _) hX' hZ hi (he.mono ?_)
  intro u hu hm
  obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hm
  change x + v = u at hvu
  exact hu (by rwa [← hvu, add_sub_cancel_left])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
