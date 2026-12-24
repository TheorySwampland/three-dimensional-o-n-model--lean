module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Basis
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Rotate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram

/-! The free state of the planar model has the same diagonal twist as every
homogeneous phase. All unit rotation generators of the plane agree up to a
sign, so the twist does not change when the state is rotated or averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {β ρ : ℝ} {i j : Fin 3} {x : Site}

namespace Generator

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem exists_plane {N : ℕ+} (hN : N.val = 2) :
    ∃ p q : Fin N, p ≠ q ∧ ∀ a : Fin N, a = p ∨ a = q :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, fun a => by
    simp only [Fin.ext_iff]
    omega⟩

theorem inner_plane {N : ℕ+} {p q : Fin N} (hpq : p ≠ q) (hs : ∀ a : Fin N, a = p ∨ a = q)
    (u v : SpinSpace N) : ⟪u, v⟫_ℝ = u p * v p + u q * v q := by
  have hu : (Finset.univ : Finset (Fin N)) = {p, q} := by
    ext a
    simpa using hs a
  rw [PiLp.inner_apply, hu, Finset.sum_pair hpq]
  simp [mul_comm]

/-- The coefficient is the determinant of the pair. -/
theorem planeRotation_eq {N : ℕ+} {p q : Fin N} (hpq : p ≠ q)
    (hs : ∀ a : Fin N, a = p ∨ a = q) (e f : Spin N) (h : ⟪e.val, f.val⟫_ℝ = 0) :
    ∃ c : ℝ, c * c = 1 ∧ planeRotation e f = c • basicRotation p q := by
  have hu : ⟪e.val, e.val⟫_ℝ = 1 := by simp
  have hv : ⟪f.val, f.val⟫_ℝ = 1 := by simp
  rw [inner_plane hpq hs] at h hu hv
  refine ⟨e.val p * f.val q - e.val q * f.val p, ?_, ?_⟩
  · linear_combination (f.val p * f.val p + f.val q * f.val q) * hu + hv -
      (e.val p * f.val p + e.val q * f.val q) * h
  · ext1 w
    rw [smul_apply, basicRotation_apply]
    simp only [planeRotation, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_plane hpq hs]
    ext a
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis, PiLp.single_apply]
    rcases hs a with rfl | rfl <;> simp [hpq, hpq.symm] <;> ring

/-- The diagonal twist is the same for all oriented orthonormal pairs. -/
theorem twist_plane {e f e' f' : Spin 2} (h : ⟪e.val, f.val⟫_ℝ = 0)
    (h' : ⟪e'.val, f'.val⟫_ℝ = 0) :
    twist β μ (planeRotation e f) (planeRotation e f) i j x =
      twist β μ (planeRotation e' f') (planeRotation e' f') i j x := by
  obtain ⟨p, q, hpq, hs⟩ := exists_plane (N := 2) rfl
  obtain ⟨c, hc, he⟩ := planeRotation_eq hpq hs e f h
  obtain ⟨d, hd, he'⟩ := planeRotation_eq hpq hs e' f' h'
  rw [he, he', twist_smul_left, twist_smul_right, twist_smul_left, twist_smul_right,
    ← mul_assoc, ← mul_assoc, hc, hd]

theorem twist_plane_rotate (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) {e f : Spin 2}
    (h : ⟪e.val, f.val⟫_ℝ = 0) :
    twist β (rotateLaw U μ) (planeRotation e f) (planeRotation e f) i j x =
      twist β μ (planeRotation e f) (planeRotation e f) i j x := by
  have hu : ⟪(rotateSpin U e).val, (rotateSpin U f).val⟫_ℝ = 0 := (U.inner_map_map _ _).trans h
  rw [twist_plane h hu, ← conjugate_planeRotation, twist_rotate]

theorem twist_plane_average {e f : Spin 2} (h : ⟪e.val, f.val⟫_ℝ = 0) :
    twist β (orthogonalAverage μ) (planeRotation e f) (planeRotation e f) i j x =
      twist β μ (planeRotation e f) (planeRotation e f) i j x := by
  rw [twist_eq_integral, orthogonalAverage, integral_mixture _ _ continuous_density]
  simp only [← twist_eq_integral, twist_plane_rotate _ h, integral_const, probReal_univ, one_smul]

/-- The free state is the rotation average of any stationary Gibbs state. -/
theorem free_eq_orbit_average (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : XY.freeState β = orthogonalAverage μ :=
  (XY.free_eq_average hβ).trans ((uniqueIsotropic_two hβ).average
    (XY.plus_stationary hβ.le) (XY.plus_gibbs β) ht hg)

theorem twist_free (hβ : 0 < β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    {e f : Spin 2} (h : ⟪e.val, f.val⟫_ℝ = 0) :
    twist β (XY.freeState β) (planeRotation e f) (planeRotation e f) i j x =
      twist β μ (planeRotation e f) (planeRotation e f) i j x := by
  rw [free_eq_orbit_average hβ ht hg, twist_plane_average h]

end Generator

open Generator

variable {N : ℕ+}

/-- One unit rotation response in one phase of the planar model gives the
response of the free state for every orthonormal pair. -/
theorem IsPhase.free_response {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsPhase β μ) (hN : N.val = 2) (hβ : 0 < β) {e f : Spin N}
    (he : ⟪e.val, f.val⟫_ℝ = 0)
    (h : HasResponse β μ (planeRotation e f) (planeRotation e f) ρ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν ∧
      ∀ e f : Spin N, ⟪e.val, f.val⟫_ℝ = 0 →
        HasResponse β ν (planeRotation e f) (planeRotation e f) ρ := by
  obtain rfl : N = 2 := PNat.eq hN
  refine ⟨XY.freeState β, XY.freeState_free hβ.le, fun e' f' he' => ?_⟩
  exact (response_congr fun i j x => (twist_free hβ hμ.stationary hμ.gibbs he').trans
    (twist_plane he' he)).mpr h

/-- The planar clause of the response law, from the onset of the stiffness and
the unit rotation responses of the phases. -/
theorem planar_response (hβ : 0 < β) (hρ : 0 < ρ ↔ 0 < spontaneousMagnetization N β)
    (h : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsPhase β μ →
      ∀ e f : Spin N, ⟪e.val, f.val⟫_ℝ = 0 →
        HasResponse β μ (planeRotation e f) (planeRotation e f) ρ) :
    N.val = 2 → (0 < ρ ↔ criticalBeta N < β) ∧
      ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsFreeBoundaryState β ν ∧
        ∀ e f : Spin N, ⟪e.val, f.val⟫_ℝ = 0 →
          HasResponse β ν (planeRotation e f) (planeRotation e f) ρ := by
  intro hN
  obtain rfl : N = 2 := PNat.eq hN
  refine ⟨hρ.trans (ordered_two_iff hβ), ?_⟩
  obtain ⟨μ, hμ, hm⟩ := exists_ergodic_maximizer 2 β
  exact ⟨XY.freeState β, XY.freeState_free hβ.le, fun e f he =>
    (response_congr fun i j x => twist_free hβ hμ.2.1 hμ.1 he).mpr
      (h μ ⟨hμ.2.1, hμ.1, hm⟩ e f he)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
