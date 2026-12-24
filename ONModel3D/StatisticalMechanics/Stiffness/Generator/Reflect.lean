module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Basis
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Rotate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Reversing one spin coordinate changes the sign of exactly those coordinate
rotations that contain it. If the state has this symmetry, the mixed twist of
two rotations vanishes whenever one but not the other contains the coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem conjugate_basicRotation (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (p q : Fin N)
    (v : SpinSpace N) : conjugate U (basicRotation p q) v =
      ⟪U (axis p), v⟫_ℝ • U (axis q) - ⟪U (axis q), v⟫_ℝ • U (axis p) := by
  have h (a : Fin N) : (U.symm v) a = ⟪U (axis a), v⟫_ℝ := by
    rw [← U.symm.inner_map_map, U.symm_apply_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [conjugate_apply, basicRotation_apply, map_sub, map_smul, map_smul, h, h]

/-- Reverse one coordinate. -/
def flip (a : Fin N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := (ℝ ∙ axis a)ᗮ.reflection

/-- The sign of a coordinate vector under the reversal. -/
def sign (a p : Fin N) : ℝ := if p = a then -1 else 1

theorem flip_axis (a p : Fin N) : flip a (axis p) = sign a p • axis p := by
  unfold sign
  split_ifs with h
  · subst p
    rw [neg_one_smul]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  · rw [one_smul]
    refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_)
    simp [axis, EuclideanSpace.inner_single_left, h]

theorem flip_fix {a e : Fin N} (h : a ≠ e) : flip a (axis e) = axis e := by
  rw [flip_axis, sign, ite_eq_right h.symm, one_smul]

theorem conjugate_flip (a p q : Fin N) :
    conjugate (flip a) (basicRotation p q) = (sign a p * sign a q) • basicRotation p q := by
  ext1 v
  rw [conjugate_basicRotation, flip_axis, flip_axis, smul_apply, basicRotation_apply]
  simp only [real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul, smul_sub,
    smul_smul]
  congr 2 <;> ring

theorem exists_flip {p q p' q' : Fin N} (e : Fin N) (h : p ≠ q) (h' : p' ≠ q')
    (hs : ¬(p = p' ∧ q = q')) (hw : ¬(p = q' ∧ q = p')) :
    ∃ a, a ≠ e ∧ (sign a p * sign a q) * (sign a p' * sign a q') = -1 := by
  have ha : ∃ a, (a = p ∨ a = q) ∧ a ≠ p' ∧ a ≠ q' := by
    by_cases hp : p = p' ∨ p = q'
    · exact ⟨q, .inr rfl, by grind, by grind⟩
    · exact ⟨p, .inl rfl, by grind, by grind⟩
  have hb : ∃ b, (b = p' ∨ b = q') ∧ b ≠ p ∧ b ≠ q := by
    by_cases hp : p' = p ∨ p' = q
    · exact ⟨q', .inr rfl, by grind, by grind⟩
    · exact ⟨p', .inl rfl, by grind, by grind⟩
  obtain ⟨a, ha, ha₁, ha₂⟩ := ha
  obtain ⟨b, hb, hb₁, hb₂⟩ := hb
  by_cases he : a = e
  · refine ⟨b, by grind, ?_⟩
    rcases hb with rfl | rfl <;> simp [sign, hb₁.symm, hb₂.symm, h', h'.symm]
  · refine ⟨a, he, ?_⟩
    rcases ha with rfl | rfl <;> simp [sign, ha₁.symm, ha₂.symm, h, h.symm]

theorem twist_flip_zero {a p q p' q' : Fin N} (hν : rotateLaw (flip a) ν = ν)
    (hs : (sign a p * sign a q) * (sign a p' * sign a q') = -1) (i j : Fin 3) (x : Site) :
    twist β ν (basicRotation p q) (basicRotation p' q') i j x = 0 := by
  have h := twist_rotate (β := β) (ν := ν) (T := basicRotation p q)
    (S := basicRotation p' q') (flip a) i j x
  rw [hν, conjugate_flip, conjugate_flip, twist_smul_left, twist_smul_right, ← mul_assoc,
    hs] at h
  linarith

theorem inner_flip_zero {a p q p' q' e : Fin N} (ha : a ≠ e)
    (hs : (sign a p * sign a q) * (sign a p' * sign a q') = -1) :
    ⟪basicRotation p q (axis e), basicRotation p' q' (axis e)⟫_ℝ = 0 := by
  have hf : (flip a).symm (axis e) = axis e := by
    rw [LinearIsometryEquiv.symm_apply_eq, flip_fix ha]
  have h (p q : Fin N) : flip a (basicRotation p q (axis e)) =
      (sign a p * sign a q) • basicRotation p q (axis e) := by
    rw [← smul_apply, ← conjugate_flip, conjugate_apply, hf]
  have hi := (flip a).inner_map_map (basicRotation p q (axis e)) (basicRotation p' q' (axis e))
  rw [h, h, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hs] at hi
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Generator
end
