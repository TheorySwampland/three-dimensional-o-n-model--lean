module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Polarization
import Mathlib.Tactic

/-! A symmetric tensor coefficient is determined by how often each
spin index occurs at each momentum. This gives a dimension bound
polynomial in each occupation number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N : ℕ+} {a : Occupation}

abbrev Shape (N : ℕ+) (a : Occupation) :=
  ∀ k : ↥a.support, Fin N → Fin (a k.val + 1)

def profile (i : Slot a → Fin N) : Shape N a := fun k c =>
  ⟨Fintype.card {t : Fin (a k.val) // i ⟨k,t⟩ = c}, by
    apply Nat.lt_succ_of_le
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)⟩

theorem permute {i j : Slot a → Fin N} (he : profile i = profile j) :
    ∃ π : Equiv.Perm (Slot a), (∀ t, (π t).1 = t.1) ∧ j ∘ π = i := by
  let E (k : ↥a.support) (c : Fin N) :
      {t : Fin (a k.val) // i ⟨k,t⟩ = c} ≃ {t : Fin (a k.val) // j ⟨k,t⟩ = c} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun (congrFun he k) c))
  let F (k : ↥a.support) : Equiv.Perm (Fin (a k.val)) :=
    Equiv.ofFiberEquiv (f := fun t => i ⟨k,t⟩) (g := fun t => j ⟨k,t⟩) (E k)
  refine ⟨Equiv.sigmaCongrRight F, fun _ => rfl, ?_⟩
  funext t
  exact Equiv.ofFiberEquiv_map (f := fun s => i ⟨t.1,s⟩) (g := fun s => j ⟨t.1,s⟩) (E t.1) t.2

theorem coefficient_eq (v : polarization N a) {i j : Slot a → Fin N}
    (he : profile i = profile j) : v.val i = v.val j := by
  obtain ⟨π,hπ,rfl⟩ := permute he
  exact (mem_polarization.mp v.property).2 π hπ j

def record (N : ℕ+) (a : Occupation) : polarization N a →ₗ[ℂ] (Shape N a → ℂ) where
  toFun v s := v.val (Function.invFun profile s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem record_profile (v : polarization N a) (i : Slot a → Fin N) :
    record N a v (profile i) = v.val i :=
  coefficient_eq v (Function.invFun_eq ⟨i,rfl⟩)

theorem record_injective (N : ℕ+) (a : Occupation) : Function.Injective (record N a) := by
  intro v w h
  refine Subtype.ext (funext fun i => ?_)
  rw [← record_profile v, ← record_profile w, h]

theorem dimension (N : ℕ+) (a : Occupation) :
    Module.finrank ℂ (polarization N a) ≤ ∏ k ∈ a.support, (a k + 1) ^ N.val := by
  refine (LinearMap.finrank_le_finrank_of_injective (record_injective N a)).trans_eq ?_
  rw [Module.finrank_pi]
  unfold Shape
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Finset.prod_coe_sort a.support (fun k => (a k + 1) ^ N.val)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
