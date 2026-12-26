module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Coefficient

/-! A cyclic vector for the stabilizer separates all smoothed vectors
by their matrix coefficients. This bounds the rank uniformly in the type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction
open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d} {n : ℕ}

theorem coefficient_injective (hR : IsType R) {x : Carrier d} (hx : orbit R x = ⊤) :
    Function.Injective (coefficient hR x) := by
  intro v w h
  have hz (g : H N) : ⟪R g.val x, v - w⟫_ℂ = 0 := by
    have he := inner_map hR g.val x (R g.val⁻¹ (v - w))
    rw [inv_apply] at he
    rw [he]
    change coefficient hR x (v - w) g⁻¹ = 0
    rw [map_sub, h, sub_self]
    rfl
  have hu (u : Carrier d) (hu : u ∈ orbit R x) : ⟪u, v - w⟫_ℂ = 0 := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      exact hz g
    | zero => rw [inner_zero_left]
    | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
    | smul _ _ _ h₁ => rw [inner_smul_left, h₁, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hu _ (hx.symm ▸ Submodule.mem_top)))

theorem rank_bound (n : ℕ) (hR : IsType R) :
    Module.finrank ℂ (LinearMap.range (average (kernel N n) R)) ≤
      Module.finrank ℂ (space N n) := by
  obtain ⟨x,hx⟩ := cyclic hR
  let S := LinearMap.range (average (kernel N n) R)
  let F : S →ₗ[ℂ] space N n := ((coefficient hR x).comp S.subtype).codRestrict _
    fun v => coefficient_mem hR x v.property
  refine LinearMap.finrank_le_finrank_of_injective (f := F) ?_
  exact fun _ _ h => Subtype.ext (coefficient_injective hR hx (congrArg Subtype.val h))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
