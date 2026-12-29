module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Translation.Definition
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Connected.Clopen

/-! # Continuous spatial motions commute with the comparison subgroup -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem same_eigenvalue (u : Motion H) {a b : H} {z w : ℂ}
    (ha : u a = z • a) (hb : u b = w • b) (hne : ⟪a,b⟫_ℂ ≠ 0) :
    z = w := by
  have form (c : H) (v : ℂ) (hc : u c = v • c) :
      (star z*v)*⟪a,c⟫_ℂ = ⟪a,c⟫_ℂ := by
    rw [mul_comm (star z) v]
    simpa only [ha, hc, inner_smul_left, inner_smul_right, starRingEnd_apply, ← mul_assoc] using
      u.inner_map_map a c
  have ha₀ : a ≠ 0 := fun h => hne (by simp [h])
  have hzz : star z*z = 1 :=
    mul_right_cancel₀ (inner_self_ne_zero.mpr ha₀) ((form a z ha).trans (one_mul _).symm)
  have hzw : star z*w = 1 := mul_right_cancel₀ hne ((form b w hb).trans (one_mul _).symm)
  have hz : star z ≠ 0 := by
    intro he
    rw [he, zero_mul] at hzz
    exact zero_ne_one hzz
  exact mul_left_cancel₀ hz (hzz.trans hzw.symm)

private theorem eig_translate (D : Subgroup (Motion H)) (T : ℂ → Motion H)
    (hn : ∀ (y : ℂ) (u : Motion H), u ∈ D → (T y)⁻¹*u*T y ∈ D)
    {x : H} (hx : x ∈ eig D) (y : ℂ) : T y x ∈ eig D := by
  intro u
  let v : D := ⟨(T y)⁻¹*u.val*T y, hn y u.val u.property⟩
  obtain ⟨z,hz⟩ := hx v
  have h := congrArg (T y) hz
  change T y ((T y).symm (u.val (T y x))) = T y (z • x) at h
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul] at h
  exact ⟨z,h⟩

/-- Strong continuity and normalization make a motion family commute with
the subgroup once its common eigenvectors generate a dense space. -/
theorem translation_commutes (D : Subgroup (Motion H))
    (hd : Dense (Submodule.span ℂ (eig D) : Set H))
    (T : ℂ → Motion H) (hT : ∀ x : H, Continuous (fun y => T y x)) (h₀ : T 0 = 1)
    (hn : ∀ (y : ℂ) (u : Motion H), u ∈ D → (T y)⁻¹*u*T y ∈ D)
    (u : D) (y : ℂ) (x : H) : u.val (T y x) = T y (u.val x) := by
  let A := (u.val*T y).toContinuousLinearEquiv.toContinuousLinearMap
  let B := (T y*u.val).toContinuousLinearEquiv.toContinuousLinearMap
  suffices h : Set.EqOn A B (eig D) from
    DFunLike.congr_fun (ContinuousLinearMap.ext_on hd h) x
  intro x hx
  change u.val (T y x) = T y (u.val x)
  by_cases hx₀ : x = 0
  · simp [hx₀]
  obtain ⟨z,hz⟩ := hx u
  let S : Set ℂ := {a | u.val (T a x) = z • T a x}
  have hclosed : IsClosed S :=
    isClosed_eq (u.val.continuous.comp (hT x)) (continuous_const.smul (hT x))
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    have ha₀ : T a x ≠ 0 := fun h => hx₀ ((T a).injective (h.trans (map_zero _).symm))
    have hpos : ⟪T a x,T a x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha₀
    have hc : Continuous (fun b : ℂ => ⟪T a x,T b x⟫_ℂ) := continuous_const.inner (hT x)
    exact Filter.mem_of_superset ((isOpen_ne_fun hc continuous_const).mem_nhds hpos) fun b hb => by
      obtain ⟨w,hw⟩ := eig_translate D T hn hx b u
      have hzw := same_eigenvalue u.val (show u.val (T a x) = z • T a x from ha) hw hb
      change u.val (T b x) = z • T b x
      rwa [hzw]
  have hzero : (0 : ℂ) ∈ S := by
    change u.val (T 0 x) = z • T 0 x
    simpa only [h₀, LinearIsometryEquiv.coe_one, id_eq] using hz
  have hall : S = Set.univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,hzero⟩
  have hy : y ∈ S := hall.symm ▸ Set.mem_univ y
  rw [hz, map_smul]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
