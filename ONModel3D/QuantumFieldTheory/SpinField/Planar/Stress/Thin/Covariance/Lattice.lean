module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Grid
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeSide

/-! # Geometric reflection of the sampled pin field

Reflection maps each block and its wall to their exact lattice images.
On the positive open side the sampled centers lie at least one whole
block step from the plane, leaving all their walls strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics
open OrderedPhase.Wick (Normal)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)
open Stiffness.Joint (site_axis site_diagonal sample_mirror height_add level_sample)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem signed_site (w : Normal) :
    ∃ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ⇑w.mirror.site = signedPermutation π ε := by
  cases w with
  | axis i =>
    refine ⟨Equiv.refl _,fun k => if k = i then -1 else 1,
      fun k => by by_cases h : k = i <;> simp [h],?_⟩
    rw [site_axis]
    funext x k
    by_cases h : k = i <;> simp [axisReflection, signedPermutation, h]
  | diagonal i j hij =>
    refine ⟨Equiv.swap i j,fun k => if k = i ∨ k = j then -1 else 1,
      fun k => by by_cases h : k = i ∨ k = j <;> simp [h],?_⟩
    rw [site_diagonal]
    funext x k
    rcases eq_or_ne k i with rfl | hki
    · simp [diagonalReflection, signedPermutation]
    rcases eq_or_ne k j with rfl | hkj
    · simp [diagonalReflection, signedPermutation, hki]
    simp [diagonalReflection, signedPermutation, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem grid_mirror (hν : IsFreeBoundaryState betaChi ν) (s q : ℕ)
    (_hs : 1 ≤ s) (hq : 1 ≤ q) (w : Normal) (f : SpinTest 1) (σ : SpinConfiguration 2) :
    Law.grid ν s q (σ ∘ w.mirror.site) f =
      Law.grid ν s q σ (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ w.mirror.reflect f) := by
  let R : Scale := ⟨q, Nat.cast_pos.mpr hq⟩
  obtain ⟨π,ε,hε,he⟩ := signed_site w
  have hm (x) : H ν s x (σ ∘ w.mirror.site) = H ν s (w.mirror.site x) σ := by
    rw [he]
    exact H_cubic hν s x π ε hε σ
  have hp (x) : w.mirror.reflect (Law.point q (w.mirror.site x)) = Law.point q x := by
    change w.mirror.reflect (samplePoint R (w.mirror.site x)) = samplePoint R x
    rw [sample_mirror, w.mirror.reflect_involutive]
  rw [Law.grid_apply, Law.grid_apply, Law.reading, Law.reading, Laplace.read, Laplace.read]
  refine Finset.sum_equiv w.mirror.site ?_ ?_
  · intro x
    rw [he]
    exact (OrderedPhase.Wall.signedPermutation_stable π ε hε (q^2) x).symm
  · intro x _
    simp only [hm, Law.weight, projectTest_apply]
    change _ = (q : ℝ) ^ (-(5 / 2 : ℝ)) *
      (f (w.mirror.reflect (Law.point q (w.mirror.site x)))) 0 * (H ν s (w.mirror.site x) σ - 1)
    rw [hp]

private theorem center_height (w : Normal) (s : ℕ) (i : Site) :
    w.mirror.height (center s i) = (64 * (s : ℤ)) * w.mirror.height i := by
  cases w with
  | axis j =>
    change center s i j = _ * (i j)
    simp [center]
  | diagonal j k hjk =>
    change center s i j + center s i k = _ * (i j + i k)
    simp [center, mul_add]

private theorem height_floor (w : Normal) (s : ℕ) {x : Site}
    (hx : x ∈ box (5 * s)) : -(10 * (s : ℤ)) ≤ w.mirror.height x := by
  have h (k : Fin 3) : -(5 * (s : ℤ)) ≤ x k := by
    simpa using (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx k)).1
  cases w with
  | axis j =>
    change _ ≤ x j
    linarith [h j]
  | diagonal j k hjk =>
    change _ ≤ x j + x k
    linarith [h j,h k]

private theorem outer_positive (w : Normal) {s : ℕ} (hs : 1 ≤ s) {i x : Site}
    (hi : 0 < w.mirror.height i) (hx : x ∈ outer s (center s i)) :
    0 < w.mirror.height x := by
  have he := height_floor w s (mem_move_iff.mp hx)
  have hh := height_add w (center s i) (x - center s i)
  rw [add_comm (center s i), sub_add_cancel,center_height] at hh
  have hs' : 1 ≤ (s : ℤ) := by exact_mod_cast hs
  have hi' : 1 ≤ w.mirror.height i := by omega
  nlinarith

/-- A common support works for every test on the open side. -/
theorem grid_strict_side (_hν : IsFreeBoundaryState betaChi ν) (s q : ℕ)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (w : Normal) :
    ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 < w.mirror.height x} ∧
      ∀ f : SpinTest 1, (∀ x, w.level x ≤ 0 → f x = 0) →
        DependsOn (fun σ => Law.grid ν s q σ f) A := by
  let V := (box (q ^ 2)).filter fun i => 0 < w.mirror.height i
  let A := V.biUnion fun i => outer s (center s i)
  refine ⟨A,A.finite_toSet,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hx
    exact outer_positive w hs (Finset.mem_filter.mp hi).2 he
  intro f hf σ τ h
  simp only [Law.grid_apply,Law.reading,Laplace.read]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hu : 0 < w.mirror.height i
  · have he : H ν s i σ = H ν s i τ := by
      refine pin_depends ν s (center s i) (block s i) 1 ?_
      intro x hx
      exact h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hu⟩,hx⟩)
    rw [he]
  · have he : w.level (Law.point q i) ≤ 0 := by
      let R : Scale := ⟨q, Nat.cast_pos.mpr hq⟩
      change w.level (samplePoint R i) ≤ 0
      rw [level_sample]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr R.property.le)
        (Int.cast_nonpos.mpr (le_of_not_gt hu))
    simp only [Law.weight,projectTest_apply,hf _ he,PiLp.zero_apply,mul_zero,zero_mul]

theorem grid_side (hν : IsFreeBoundaryState betaChi ν) (s q : ℕ)
    (hs : 1 ≤ s) (hq : 1 ≤ q) (w : Normal) :
    ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 ≤ w.mirror.height x} ∧
      ∀ f : SpinTest 1, (∀ x, w.level x ≤ 0 → f x = 0) →
        DependsOn (fun σ => Law.grid ν s q σ f) A := by
  obtain ⟨A,hA,hp,hd⟩ := grid_strict_side hν s q hs hq w
  exact ⟨A,hA,fun x hx => (show 0 < w.mirror.height x from hp hx).le,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
