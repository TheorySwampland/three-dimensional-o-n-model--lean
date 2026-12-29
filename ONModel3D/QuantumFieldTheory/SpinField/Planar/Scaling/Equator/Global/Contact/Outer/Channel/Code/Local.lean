module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Completion

/-! Apply a partial isometry on the quantum part after reading its
classical register. Its output may retain the register or keep a label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

def register {A U : Type} [DecidableEq U] (u : U) (x : A → ℝ) (s : A × U) : ℝ :=
  if s.2 = u then x s.1 else 0

variable {A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]

omit [Fintype V] in
private theorem register_unit_mul (v : V) (u w : U) :
    single v u (1 : ℝ) * single w w (1 : ℝ) =
      if u = w then single v u 1 else 0 := by
  by_cases h : u = w
  · subst w
    rw [ite_eq_left rfl, single_mul_single_same, one_mul]
  · rw [ite_eq_right h, single_mul_single_of_ne _ _ _ _ h]

omit [Fintype B] [Fintype V] [DecidableEq A] [DecidableEq B] in
private theorem register_action (F : Matrix B A ℝ) (v : V) (u w : U) (x : A → ℝ) :
    (F ⊗ₖ single v u 1) *ᵥ register w x =
      if u = w then register v (F *ᵥ x) else 0 := by
  ext ⟨b,z⟩
  by_cases h : u = w
  · subst w
    by_cases hz : z = v
    · subst z
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, single,
        register, mul_ite, ite_mul]
    · simp [Matrix.mulVec, dotProduct, kroneckerMap_apply, single,
        register, hz, Ne.symm hz]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, single,
      register, h, mul_ite, ite_mul]

theorem record_channel [Nonempty B] [Nonempty V]
    (F : U → Matrix B A ℝ) (label : U → V)
    (hF : ∀ u, F u * ((F u)ᵀ * F u) = F u) :
    ∃ c : Channel (A × U) (B × V), ∀ (u v : U) (x y : A → ℝ),
      ((F u)ᵀ * F u) *ᵥ x = x → ((F v)ᵀ * F v) *ᵥ y = y →
      c.map (vecMulVec (register u x) (register v y)) =
        if u = v then vecMulVec (register (label u) (F u *ᵥ x))
          (register (label v) (F v *ᵥ y)) else 0 := by
  let S (u : U) : Matrix (B × V) (A × U) ℝ := F u ⊗ₖ single (label u) u 1
  let E : Matrix (A × U) (A × U) ℝ :=
    ∑ u, ((F u)ᵀ * F u) ⊗ₖ single u u 1
  have he : (∑ u, (S u)ᵀ * S u) = E := by
    simp only [S, E, ← kroneckerMap_transpose, transpose_single, ← mul_kronecker_mul,
      single_mul_single_same, one_mul]
  have hs (u : U) : S u * E = S u := by
    simp only [E]
    rw [Matrix.mul_sum, Finset.sum_eq_single u]
    · simp only [S, ← mul_kronecker_mul, hF, single_mul_single_same, one_mul]
    · intro v _ hv
      simp only [S, ← mul_kronecker_mul, register_unit_mul, ite_eq_right (Ne.symm hv), kronecker_zero]
    · exact fun hu => (hu (Finset.mem_univ _)).elim
  obtain ⟨c,hc⟩ := complete S E he hs
  refine ⟨c, ?_⟩
  have hfix (u : U) (x : A → ℝ) (hx : ((F u)ᵀ * F u) *ᵥ x = x) :
      E *ᵥ register u x = register u x := by
    simp only [E]
    rw [Matrix.sum_mulVec, Finset.sum_eq_single u]
    · rw [register_action, ite_eq_left rfl, hx]
    · intro v _ hv
      rw [register_action, ite_eq_right hv]
    · exact fun hu => (hu (Finset.mem_univ _)).elim
  intro u v x y hx hy
  rw [hc _ _ (hfix u x hx) (hfix v y hy)]
  simp only [S, register_action]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl, Finset.sum_eq_single u]
    · simp only [ite_true]
    · intro w _ hw
      simp [hw]
    · exact fun hu => (hu (Finset.mem_univ _)).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w = u
    · subst w
      simp [h]
    · simp [hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
