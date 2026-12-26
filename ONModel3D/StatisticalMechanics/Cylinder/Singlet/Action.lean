module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition
import Mathlib.Tactic

/-! The scalar representation and evaluation on its distinguished unit vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

/-- The trivial representation on the one-dimensional carrier. -/
def action (N : ℕ+) : Action N 1 := Representation.trivial ℂ _ _

theorem action_apply (g : GroupO N) (x : Carrier 1) : action N g x = x := rfl

theorem isType (N : ℕ+) : IsType (action N) := by
  refine ⟨?_, fun _ => continuous_const, fun _ _ => rfl⟩
  have h : Module.finrank ℂ (Carrier 1) = 1 := finrank_euclideanSpace_fin
  let : IsSimpleOrder (Submodule ℂ (Carrier 1)) := is_simple_module_of_finrank_eq_one h
  let : Nontrivial (Subrepresentation (action N)) :=
    ⟨⊥, ⊤, fun he => bot_ne_top (α := Submodule ℂ (Carrier 1))
      (congrArg Subrepresentation.toSubmodule he)⟩
  refine ⟨fun W => ?_⟩
  exact (eq_bot_or_eq_top W.toSubmodule).imp
    (fun hw => Subrepresentation.toSubmodule_injective hw)
    (fun hw => Subrepresentation.toSubmodule_injective hw)

def unit : Carrier 1 := WithLp.toLp 2 fun _ => (1 : ℂ)

theorem unit_coord : unit 0 = 1 := rfl

theorem coord_smul_unit (x : Carrier 1) : x 0 • unit = x := by
  apply PiLp.ext
  intro i
  have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
  rw [hi, PiLp.smul_apply, unit_coord, smul_eq_mul, mul_one]

/-- Intertwiners from this line will be identified by their value on the unit vector. -/
def eval (M : Type) [AddCommGroup M] [Module ℂ M] : (Carrier 1 →ₗ[ℂ] M) ≃ₗ[ℂ] M where
  toFun F := F unit
  invFun v :=
    { toFun := fun x => x 0 • v
      map_add' := fun x y => by rw [PiLp.add_apply, add_smul]
      map_smul' := fun c x => by rw [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
  left_inv F := by
    apply LinearMap.ext
    intro x
    change x 0 • F unit = F x
    rw [← map_smul, coord_smul_unit]
  right_inv v := by
    change unit 0 • v = v
    rw [unit_coord, one_smul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_apply {M : Type} [AddCommGroup M] [Module ℂ M] (F : Carrier 1 →ₗ[ℂ] M) :
    eval M F = F unit := rfl

theorem eval_symm_apply {M : Type} [AddCommGroup M] [Module ℂ M] (v : M) (x : Carrier 1) :
    (eval M).symm v x = x 0 • v := rfl

theorem rotate_empty {J : Type} [Fintype J] [DecidableEq J] [IsEmpty J]
    (g : GroupO N) (v : Tensor N J) : rotate g v = v := by
  funext i
  unfold rotate
  rw [Fintype.sum_unique, Fintype.prod_empty, one_mul]
  exact congrArg v (Subsingleton.elim _ _)

theorem degree (N : ℕ+) {b : ℝ} (hb : 0 ≤ b) : DegreeLE (action N) b := by
  refine ⟨0, by simpa using hb, (eval (Tensor N (Fin 0))).symm (fun _ => 1), ?_, ?_⟩
  · intro x y h
    have he := congrFun h Fin.elim0
    simp only [eval_symm_apply, Pi.smul_apply, smul_eq_mul, mul_one] at he
    exact (coord_smul_unit x).symm.trans ((congrArg (· • unit) he).trans (coord_smul_unit y))
  · intro g v
    rw [action_apply, rotate_empty]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
