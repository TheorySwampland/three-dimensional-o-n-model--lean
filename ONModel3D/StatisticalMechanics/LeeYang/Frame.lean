module

public import ONModel3D.StatisticalMechanics.LeeYang.Definition
public import ONModel3D.StatisticalMechanics.LeeYang.Dilation
public import ONModel3D.StatisticalMechanics.LeeYang.Operator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! A coordinate frame for an arbitrary unit axis. Each bond and each
transverse penalty equals a square interaction in this frame up to a
constant, because the axial and transverse squares sum to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MeasureTheory
open PhaseDiagram (rotatePoint rotateSpin rotateSpin_measurePreserving)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {a : Fin N} {e : Spin N} {U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}

/-- Component along the unit axis. -/
def axial (e s : Spin N) : ℝ := ⟪e.val, s.val⟫_ℝ

/-- Component orthogonal to the unit axis. -/
def lateral (e s : Spin N) : transverse e := (transverse e).orthogonalProjectionOnto s.val

/-- Read a transverse vector in the original frame. -/
def back (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : transverse e →ₗ[ℝ] SpinSpace N :=
  U.symm.toLinearEquiv.toLinearMap ∘ₗ (transverse e).subtype

theorem norm_back (d : transverse e) : ‖back U d‖ = ‖d‖ := U.symm.norm_map d.val

theorem back_axis (hU : U (EuclideanSpace.single a 1) = e.val) (d : transverse e) :
    back U d a = 0 := by
  change (U.symm d.val) a = 0
  have h : ⟪EuclideanSpace.single a (1 : ℝ), U.symm d.val⟫_ℝ = 0 := by
    rw [← U.inner_map_map, U.apply_symm_apply, hU]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp d.property
  simpa [EuclideanSpace.inner_single_left] using h

theorem inner_back (d : transverse e) (s : Spin N) :
    ⟪back U d, s.val⟫_ℝ = ⟪d, lateral e (rotatePoint U s)⟫_ℝ := by
  rw [lateral, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪U.symm d.val, s.val⟫_ℝ = ⟪d.val, U s.val⟫_ℝ
  rw [← U.inner_map_map, U.apply_symm_apply]

theorem axial_rotate (hU : U (EuclideanSpace.single a 1) = e.val) (s : Spin N) :
    axial e (rotatePoint U s) = s.val a := by
  change ⟪e.val, U s.val⟫_ℝ = _
  rw [← hU, U.inner_map_map]
  simp [EuclideanSpace.inner_single_left]

theorem axis_sq_add (e s : Spin N) : axial e s^2 + ‖lateral e s‖^2 = 1 := by
  have h := (ℝ ∙ e.val).norm_sq_eq_add_norm_sq_projection s.val
  have h1 : ‖(ℝ ∙ e.val).orthogonalProjectionOnto s.val‖^2 = axial e s^2 := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
      Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere e), norm_smul,
      norm_eq_of_mem_sphere e, mul_one, Real.norm_eq_abs, sq_abs]
    rfl
  rw [h1, norm_eq_of_mem_sphere s, one_pow] at h
  exact h.symm

variable {V : Type*} [Fintype V] {H : (V → Spin N) → ℝ}

/-- Coupling of the components orthogonal to the axis, with equality allowed in the norm bound. -/
theorem Admits.bond (h : Admits a H) (hU : U (EuclideanSpace.single a 1) = e.val) (u v : V)
    {J : ℝ} {L : transverse e →L[ℝ] transverse e} (hL : ‖L‖ ≤ J) :
    Admits a fun σ => H σ + (J * axial e (rotatePoint U (σ u)) *
      axial e (rotatePoint U (σ v)) +
        ⟪lateral e (rotatePoint U (σ u)), L (lateral e (rotatePoint U (σ v)))⟫_ℝ) := by
  classical
  let _ : Nonempty V := ⟨u⟩
  have hJ : 0 ≤ J/2 := div_nonneg ((norm_nonneg L).trans hL) zero_le_two
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_dilation L hL
  let r := Real.sqrt (J/2)
  have hr : r^2 = J/2 := Real.sq_sqrt hJ
  let s (i : V) : ℝ := (if i = u then r else 0) + (if i = v then r else 0)
  let c (l) (i : V) : SpinSpace N :=
    (if i = u then back U (p l) else 0) + (if i = v then back U (q l) else 0)
  have hc (l i) : c l i a = 0 := by
    simp only [c, PiLp.add_apply]
    split <;> split <;> simp [back_axis hU]
  have hs (i : V) (w : _ → ℝ) (hw : ∑ l, (w l)^2 ≤ 1) : ‖∑ l, w l • c l i‖ ≤ s i := by
    have hP : ‖∑ l, w l • p l‖ ≤ r := norm_combination_le (Real.sqrt_nonneg _)
      (fun y => by rw [hp, hr]) hw
    have hQ : ‖∑ l, w l • q l‖ ≤ r := norm_combination_le (Real.sqrt_nonneg _)
      (fun y => by rw [hq, hr]) hw
    have he : ∑ l, w l • c l i = (if i = u then back U (∑ l, w l • p l) else 0) +
        (if i = v then back U (∑ l, w l • q l) else 0) := by
      simp only [c, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
      split <;> split <;> simp
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> split
    · rwa [norm_back]
    · simp
    · rwa [norm_back]
    · simp
  convert (h.square hc hs).shift (-J) using 1
  funext σ
  have hx (w : V) := axial_rotate hU (σ w)
  have h1 : ∑ i, s i * (σ i).val a = r * (σ u).val a + r * (σ v).val a := by
    simp [s, add_mul, Finset.sum_add_distrib]
  have h2 (l) : ∑ i, ⟪c l i, (σ i).val⟫_ℝ =
      ⟪p l, lateral e (rotatePoint U (σ u))⟫_ℝ + ⟪q l, lateral e (rotatePoint U (σ v))⟫_ℝ := by
    have hi (i : V) : ⟪c l i, (σ i).val⟫_ℝ =
        (if i = u then ⟪back U (p l), (σ i).val⟫_ℝ else 0) +
          (if i = v then ⟪back U (q l), (σ i).val⟫_ℝ else 0) := by
      simp only [c, inner_add_left]
      split <;> split <;> simp
    simp only [hi, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      inner_back]
  have h3 := axis_sq_add e (rotatePoint U (σ u))
  have h4 := axis_sq_add e (rotatePoint U (σ v))
  have h5 := hp (lateral e (rotatePoint U (σ u)))
  have h6 := hq (lateral e (rotatePoint U (σ v)))
  have h7 := hpq (lateral e (rotatePoint U (σ u))) (lateral e (rotatePoint U (σ v)))
  rw [hx] at h3 h4
  simp only [LeeYang.square, h1, h2, hx, add_sq, Finset.sum_add_distrib, h5, h6, mul_assoc,
    ← Finset.mul_sum, h7]
  linear_combination (-(σ u).val a^2 - (σ v).val a^2 - 2 * (σ u).val a * (σ v).val a) * hr -
    (J/2) * h3 - (J/2) * h4

/-- A positive semidefinite transverse penalty at one site. -/
theorem Admits.penalty (h : Admits a H) (hU : U (EuclideanSpace.single a 1) = e.val) (v : V)
    {A : transverse e →L[ℝ] transverse e} (hA : A.IsPositive) :
    Admits a fun σ => H σ - ⟪lateral e (rotatePoint U (σ v)),
      A (lateral e (rotatePoint U (σ v)))⟫_ℝ := by
  classical
  let _ : Nonempty V := ⟨v⟩
  let T : transverse e →L[ℝ] transverse e := ‖A‖ • .id ℝ _ - A
  have hTy (y z : transverse e) : ⟪y, T z⟫_ℝ = ‖A‖ * ⟪y, z⟫_ℝ - ⟪y, A z⟫_ℝ := by
    simp [T, inner_sub_right, real_inner_smul_right]
  have hsym (y z : transverse e) : ⟪A y, z⟫_ℝ = ⟪y, A z⟫_ℝ := hA.isSymmetric y z
  have hpos (y : transverse e) : 0 ≤ ⟪y, A y⟫_ℝ := by
    rw [← hsym]
    exact hA.inner_nonneg_left y
  have hT : T.IsPositive := by
    refine (ContinuousLinearMap.isPositive_iff T).mpr ⟨fun y z => ?_, fun y => ?_⟩
    · change ⟪T y, z⟫_ℝ = ⟪y, T z⟫_ℝ
      rw [real_inner_comm, hTy, hTy, real_inner_comm y z, ← hsym, real_inner_comm y (A z)]
    · rw [real_inner_comm, hTy, real_inner_self_eq_norm_sq, sub_nonneg]
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (A.le_opNorm y)
        (norm_nonneg y)).trans_eq (by ring))
  obtain ⟨d, hd⟩ := exists_squares hT
  let r := Real.sqrt ‖A‖
  have hr : r^2 = ‖A‖ := Real.sq_sqrt (norm_nonneg A)
  let s (i : V) : ℝ := if i = v then r else 0
  let c (l) (i : V) : SpinSpace N := if i = v then back U (d l) else 0
  have hc (l i) : c l i a = 0 := by
    simp only [c]
    split <;> simp [back_axis hU]
  have hs (i : V) (w : _ → ℝ) (hw : ∑ l, (w l)^2 ≤ 1) : ‖∑ l, w l • c l i‖ ≤ s i := by
    have hP : ‖∑ l, w l • d l‖ ≤ r := norm_combination_le (Real.sqrt_nonneg _)
      (fun y => by
        rw [hd, hTy, hr, real_inner_self_eq_norm_sq]
        exact sub_le_self _ (hpos y)) hw
    have he : ∑ l, w l • c l i = if i = v then back U (∑ l, w l • d l) else 0 := by
      simp only [c, map_sum, map_smul]
      split <;> simp
    rw [he]
    simp only [s]
    split
    · rwa [norm_back]
    · simp
  convert (h.square hc hs).shift (-‖A‖) using 1
  funext σ
  have h1 : ∑ i, s i * (σ i).val a = r * (σ v).val a := by simp [s]
  have h2 (l) : ∑ i, ⟪c l i, (σ i).val⟫_ℝ = ⟪d l, lateral e (rotatePoint U (σ v))⟫_ℝ := by
    have hi (i : V) : ⟪c l i, (σ i).val⟫_ℝ =
        if i = v then ⟪back U (d l), (σ i).val⟫_ℝ else 0 := by
      simp only [c]
      split <;> simp
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inner_back]
  have h3 := axis_sq_add e (rotatePoint U (σ v))
  rw [axial_rotate hU] at h3
  simp only [LeeYang.square, h1, h2, hd, hTy, real_inner_self_eq_norm_sq, mul_pow, hr]
  linear_combination (-‖A‖) * h3

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
