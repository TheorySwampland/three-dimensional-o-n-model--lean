module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Realization

/-!
# Characterization on all bounded cylinder tests

Internal invariance of a candidate functional passes to Haar averages
because its restriction to each sufficiently large support cube has a
bounded density. This removes the scalar restriction in the uniqueness
argument. No translation invariance is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open Construction (freeCube HasDualBound)

variable {n : ℕ} {c : Part} {X U : Observable} {L : Observable → Tensor}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B δ : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

namespace IsCylinderDual

private def domain (n : ℕ) : Submodule ℝ Observable where
  carrier := {X | IsBoundedObservable X ∧ DependsOn X (box n : Set Site)}
  zero_mem' := ⟨.of_continuous continuous_const, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hX, hx⟩ ⟨hY, hy⟩
    refine ⟨hX.add hY, ?_⟩
    intro σ τ e
    simp only [Pi.add_apply, hx e, hy e]
  smul_mem' := by
    rintro a X ⟨hX, hx⟩
    refine ⟨hX.smul a, ?_⟩
    intro σ τ e
    simp only [Pi.smul_apply, hx e]

private theorem cylinder (v : domain n) : IsCylinderProbe v.val :=
  ⟨v.property.1, n, v.property.2⟩

private def entry (h : IsCylinderDual c U L) (n : ℕ) (i j : Fin 3) :
    domain n →ₗ[ℝ] ℝ where
  toFun X := L X.val i j
  map_add' X Y := by
    have he := h.linear (cylinder X) (cylinder Y) 1 1
    rw [one_smul, one_smul, one_smul, one_smul] at he
    exact congrArg (fun T : Tensor => T i j) he
  map_smul' a X := by
    have he := h.linear (cylinder X) (cylinder X) a 0
    simp only [zero_smul, add_zero] at he
    exact congrArg (fun T : Tensor => T i j) he

/-- Pointwise invariance under each internal rotation implies invariance
under averaging over all internal rotations. -/
theorem internalAverage_eq (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (hX : IsCylinderProbe X) : L (internalAverage X) = L X := by
  ext i j
  obtain ⟨C, hC, hbound⟩ := hb i j
  obtain ⟨r, hr⟩ := hX.2
  obtain ⟨n, hn, hrn⟩ := (hbound.and (eventually_ge_atTop r)).exists
  have hx := dependsOn_box_mono hrn hr
  obtain ⟨d, hd, hdC, hread⟩ := WallDensity.exists_density_of_bound
    (μ := (freeCube n).toMeasure) (domain n) (entry h n i j)
    (fun v => v.property.1) (by positivity : 0 ≤ C * (n : ℝ) ^ (3 + δ))
    (fun v => hn _ v.property.1 v.property.2)
  have hd' : IsBoundedObservable d := ⟨hd, _, hdC⟩
  have hread' (F : Observable) (hF : IsBoundedObservable F)
      (hf : DependsOn F (box n : Set Site)) :
      L F i j = ∫ σ, d σ * F σ ∂(freeCube n).toMeasure :=
    hread ⟨F, hF, hf⟩
  have hrot (g : SpinGroup 2) :
      (∫ σ, d σ * X (rotateConfig (spinAction g) σ) ∂(freeCube n).toMeasure) = L X i j := by
    have hv : DependsOn (X ∘ rotateConfig (spinAction g)) (box n : Set Site) := by
      intro σ τ e
      apply hx
      intro a ha
      change rotatePoint (spinAction g) (σ a) = rotatePoint (spinAction g) (τ a)
      rw [e a ha]
    exact (hread' _ (hX.rotate (spinAction g)).1 hv).symm.trans
      (congrArg (fun T : Tensor => T i j) (h.invariant hX _))
  rw [hread' _ hX.1.internalAverage (internalAverage_dependsOn hx),
    integral_mul_internalAverage_swap _ hd' hX.1]
  simp only [hrot, integral_const, probReal_univ, one_smul]

end IsCylinderDual

theorem Calibrated.unique_signedResponse (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : Part, ∀ L : Observable → Tensor,
      IsCylinderDual c (template Δ B z (D.base c) (polarization c)) L →
      ∀ δ : ℝ, δ < η → HasCylinderDensityBound L δ →
        ∀ X, IsCylinderProbe X → L X = signedResponse D c X := by
  obtain ⟨η, hη, hu⟩ := h.unique_dualTensor hν
  refine ⟨η, hη, ?_⟩
  intro c L hL δ hd hb X hX
  rw [← hL.internalAverage_eq hb hX, signedResponse]
  exact hu c L hL.restrict δ hd hb.restrict _ hX.internalAverage

/-- Both channels share a positive threshold for uniqueness. Individual
wall representatives are chosen at each support scale with the measured bound. -/
theorem Calibrated.signedResponse_characterization (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν)
    (hb : ∀ c : Part, HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : Part,
      let U := template Δ B z (D.base c) (polarization c)
      IsCylinderDual c U (signedResponse D c) ∧
      (∀ δ : ℝ, 0 < δ → HasCylinderDensityBound (signedResponse D c) δ) ∧
      (∀ L : Observable → Tensor, IsCylinderDual c U L →
        ∀ δ : ℝ, δ < η → HasCylinderDensityBound L δ →
        ∀ X, IsCylinderProbe X → L X = signedResponse D c X) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ d : SpinConfiguration 2 → Tensor,
        IsWallDensity c (signedResponse D c) n d ∧
        (∀ σ i j, |d σ i j| ≤ C * (n : ℝ) ^ 3 / D.factor c n) ∧
        ∀ X, IsBoundedObservable X → DependsOn X (box n : Set Site) →
          ∀ i j, signedResponse D c X i j = ∫ σ, d σ i j * X σ ∂(freeCube n).toMeasure := by
  obtain ⟨η, hη, hu⟩ := h.unique_signedResponse hν
  refine ⟨η, hη, fun c => ⟨h.isCylinderDual hν c,
    fun _ hδ => h.signedResponse_density_bound (hb c) hδ, hu c, ?_⟩⟩
  obtain ⟨C, hC, hd⟩ := h.exists_wall_density hν (hb c)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨d, hrep, hbound⟩ := hn
  refine ⟨d, ⟨hrep.scalar, hrep.support, hrep.symmetric, hrep.component, ?_⟩, hbound,
    fun _ hX hx => hrep.represents_cylinder hX hx⟩
  intro X hX hx
  rw [signedResponse_of_scalar _ _ hX]
  exact hrep.represents _ hX hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
