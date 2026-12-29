module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reduce
import Mathlib.Tactic.Ring

/-! Vacuum invariance for a unitary eliminates the two defects of
its compression when they commute with a cyclic algebra. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open ContinuousLinearMap Loop.Time.Light.Recover
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : H →ₗᵢ[ℂ] E} {Ω : H} {A M : VonNeumannAlgebra H} {S T : E →L[ℂ] E}

private theorem eq_one_of_cyclic {B : H →L[ℂ] H} (hB : B ∈ A.commutant)
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω}) (hΩ : B Ω = Ω) :
    B = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change B x = x
  have hs : {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω} ⊆ {y : H | B y = y} := by
    rintro _ ⟨U,hU,rfl⟩
    have h := congrArg (fun C : H →L[ℂ] H => C Ω)
      ((VonNeumannAlgebra.mem_commutant_iff.mp hB) U hU).symm
    exact h.trans (congrArg U hΩ)
  exact closure_minimal hs (isClosed_eq B.continuous continuous_id) (hcyc x)

private theorem norm_apply_sq_of_star_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {C : K →L[ℂ] K} (hC : star C * C = 1) (x : K) :
    ‖C x‖ ^ 2 = ‖x‖ ^ 2 := by
  calc
    _ = (⟪x,(star C * C) x⟫_ℂ).re := C.apply_norm_sq_eq_inner_adjoint_right x
    _ = _ := by
      rw [hC]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private theorem action_of_products (hT : star T * T = 1)
    (hb : star (pullback V T) * pullback V T = 1) (x : H) :
    T (V x) = V (pullback V T x) := by
  have h : ‖V (pullback V T x) - T (V x)‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),V.norm_map,← pullback_inner,
      ← norm_sq_eq_re_inner (𝕜 := ℂ),norm_apply_sq_of_star_mul hT,V.norm_map,
      norm_apply_sq_of_star_mul hb]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (by decide)).mp h))).symm

/-- It suffices that the two products defining the defects commute with the cyclic algebra. -/
theorem Reduces.of_unitary_products (hu : T ∈ unitary (E →L[ℂ] E)) (ht : pullback V T ∈ M)
    (h₁ : star (pullback V T) * pullback V T ∈ A.commutant)
    (h₂ : pullback V T * star (pullback V T) ∈ A.commutant)
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hΩ : T (V Ω) = V (pullback V T Ω))
    (hΩ' : star T (V Ω) = V (star (pullback V T) Ω)) :
    Reduces V M T := by
  obtain ⟨hu₁,hu₂⟩ := Unitary.mem_iff.mp hu
  let b := pullback V T
  have hv₁ : (star b * b) Ω = Ω := by
    apply ext_inner_left ℂ
    intro x
    change ⟪x,star (pullback V T) (pullback V T Ω)⟫_ℂ = ⟪x,Ω⟫_ℂ
    rw [← pullback_star,pullback_inner,← hΩ]
    change ⟪V x,(star T * T) (V Ω)⟫_ℂ = _
    rw [hu₁]
    exact V.inner_map_map x Ω
  have hv₂ : (b * star b) Ω = Ω := by
    apply ext_inner_left ℂ
    intro x
    change ⟪x,pullback V T (star (pullback V T) Ω)⟫_ℂ = ⟪x,Ω⟫_ℂ
    rw [pullback_inner,← hΩ']
    change ⟪V x,(T * star T) (V Ω)⟫_ℂ = _
    rw [hu₂]
    exact V.inner_map_map x Ω
  have hb₁ : star b * b = 1 := eq_one_of_cyclic h₁ hcyc hv₁
  have hb₂ : b * star b = 1 := eq_one_of_cyclic h₂ hcyc hv₂
  refine ⟨ht,action_of_products hu₁ hb₁,fun x => ?_⟩
  rw [← pullback_star]
  apply action_of_products
  · simpa only [star_star] using hu₂
  rw [pullback_star,star_star]
  exact hb₂

/-- Vacuum invariance of a unitary and its adjoint implies reduction in the physical space. -/
theorem Reduces.of_unitary (hu : T ∈ unitary (E →L[ℂ] E)) (ht : pullback V T ∈ M)
    (hl : M ≤ A.commutant)
    (hcyc : Dense {y : H | ∃ S : H →L[ℂ] H, S ∈ A ∧ y = S Ω})
    (hΩ : T (V Ω) = V (pullback V T Ω))
    (hΩ' : star T (V Ω) = V (star (pullback V T) Ω)) :
    Reduces V M T := by
  have ht' : star (pullback V T) ∈ M := star_mem (s := M) ht
  exact Reduces.of_unitary_products hu ht (hl (M.mul_mem ht' ht))
    (hl (M.mul_mem ht ht')) hcyc hΩ hΩ'

theorem Reduces.add (hs : Reduces V M S) (ht : Reduces V M T) : Reduces V M (S + T) := by
  have he : pullback V (S + T) = pullback V S + pullback V T := by
    ext x
    simp [pullback]
  refine ⟨he.symm ▸ M.add_mem hs.mem ht.mem,fun x => ?_,fun x => ?_⟩
  · simp only [he,add_apply,map_add,hs.act,ht.act]
  · simp only [he,star_add,add_apply,map_add,hs.adj,ht.adj]

theorem Reduces.smul (ht : Reduces V M T) (c : ℂ) : Reduces V M (c • T) := by
  have he : pullback V (c • T) = c • pullback V T := by
    ext x
    simp [pullback]
  refine ⟨he.symm ▸ M.toStarSubalgebra.smul_mem ht.mem c,fun x => ?_,fun x => ?_⟩
  · simp only [he,smul_apply,map_smul,ht.act]
  · simp only [he,star_smul,smul_apply,map_smul,ht.adj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
