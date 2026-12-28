module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Root
import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! A closed spectral cut of a symmetric contraction on a real
Hilbert space. Only the quadratic form bound and invariance of the
upper space are needed in the radial application. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem cut (A : H →L[ℝ] H) (hs : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hn : ∀ x, ‖A x‖ ≤ ‖x‖) {a : ℝ} (ha : 0 < a) :
    ∃ E : Submodule ℝ H, IsClosed (E : Set H) ∧
      (∀ T : H →L[ℝ] H, Commute T A → ∀ x ∈ E, T x ∈ E) ∧
      (∀ x ∈ E, a * ‖x‖ ≤ ‖A x‖) ∧
      ∀ x ∈ Eᗮ, ⟪x, A x⟫ ≤ a * ‖x‖ ^ 2 := by
  let S : H →L[ℝ] H := (1 + a)⁻¹ • (A - a • 1)
  have hS (x : H) : S x = (1 + a)⁻¹ • (A x - a • x) := rfl
  have h₁ (x y : H) : ⟪S x, y⟫ = ⟪x, S y⟫ := by
    rw [hS, hS, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, hs, real_inner_smul_left, real_inner_smul_right]
  have h₂ (x : H) : ‖S x‖ ≤ ‖x‖ := by
    rw [hS, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + a)⁻¹),
      inv_mul_le_iff₀ (by positivity : 0 < 1 + a)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha.le, add_mul, one_mul]
    exact add_le_add (hn x) le_rfl

  obtain ⟨P,hp,hq,hr⟩ := Root.exists_root S h₁ h₂
  let E := (P - S).ker
  have hm (x : H) : x ∈ E ↔ P x = S x := by
    change P x - S x = 0 ↔ _
    exact sub_eq_zero
  have hu (x : H) :
      ⟪x, S x⟫ = (1 + a)⁻¹ * (⟪x, A x⟫ - a * ‖x‖ ^ 2) := by
    rw [hS, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  refine ⟨E, (P - S).isClosed_ker, ?_, ?_, ?_⟩
  · intro T hT x hx
    have hc : Commute T S := (hT.sub_right ((Commute.one_right T).smul_right a)).smul_right _
    have hP : T (P x) = P (T x) := DFunLike.congr_fun (hr T hc).eq x
    have hS' : T (S x) = S (T x) := DFunLike.congr_fun hc.eq x
    rw [hm, ← hP, ← hS', (hm x).mp hx]
  · intro x hx
    by_cases hz : x = 0
    · simp [hz]
    have ht := hq x
    rw [(hm x).mp hx, hu, inv_mul_eq_div] at ht
    rw [le_div_iff₀ (by positivity : 0 < 1 + a), zero_mul] at ht
    have he := sub_nonneg.mp ht
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
    linarith only [he, real_inner_le_norm x (A x)]
  · intro x hx
    have hS' : S (P x) = P (S x) := DFunLike.congr_fun (hr S (Commute.refl S)).eq x
    have hp' : P (P x) = S (S x) := DFunLike.congr_fun hp x
    have hmem : P x + S x ∈ E := by
      rw [hm, map_add, map_add, hp', hS', add_comm]
    have he := (E.mem_orthogonal' x).mp hx _ hmem
    rw [inner_add_right] at he
    have ht : ⟪x, S x⟫ ≤ 0 := by linarith only [he, hq x]
    rw [hu, inv_mul_eq_div] at ht
    rw [div_le_iff₀ (by positivity : 0 < 1 + a), zero_mul] at ht
    exact sub_nonpos.mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
