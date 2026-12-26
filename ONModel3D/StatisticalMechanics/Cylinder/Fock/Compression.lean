module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Multiplicity
import Mathlib.Tactic

/-! Restriction to the transverse coordinates and extension by zero identify the two tensor models. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

/-- The complexified transverse block, in the same coordinates as the rotor. -/
def W (g : H N) : Matrix (Axis N) (Axis N) ℂ :=
  Matrix.of fun i j => (g.val.val i.val j.val : ℂ)

def embed (i : Slot a → Axis N) : Slot a → Fin N := fun t => (i t).val

theorem embed_injective : Function.Injective (embed (a := a) (N := N)) :=
  fun _ _ h => funext fun t => Subtype.ext (congrFun h t)

theorem outside {i : Slot a → Fin N} (h : i ∉ Set.range embed) : ∃ t, i t = 0 := by
  by_contra! hn
  exact h ⟨fun t => ⟨i t, Fin.pos_iff_ne_zero.mpr (hn t)⟩, rfl⟩

def extend (v : symmetric (Axis N) a) (i : Slot a → Fin N) : ℂ :=
  if h : ∀ t, 0 < i t then v.val (fun t => ⟨i t, h t⟩) else 0

theorem extend_embed (v : symmetric (Axis N) a) (i : Slot a → Axis N) :
    extend v (embed i) = v.val i := by
  unfold extend
  exact dite_eq_left (fun t => (i t).property)

theorem extend_zero (v : symmetric (Axis N) a) {i : Slot a → Fin N} (h : ∃ t, i t = 0) :
    extend v i = 0 := by
  obtain ⟨t, ht⟩ := h
  exact dite_eq_right fun hp => (hp t).ne' ht

theorem extend_mem (v : symmetric (Axis N) a) : extend v ∈ polarization N a := by
  refine ⟨fun _ => extend_zero v, ?_⟩
  intro π hπ i
  by_cases hi : i ∈ Set.range embed
  · obtain ⟨j, rfl⟩ := hi
    change extend v (embed (j ∘ π)) = extend v (embed j)
    rw [extend_embed, extend_embed, symmetric_apply v π hπ]
  obtain ⟨t, ht⟩ := outside hi
  have hc : (i ∘ π) (π.symm t) = 0 := by rw [Function.comp_apply, π.apply_symm_apply, ht]
  rw [extend_zero v ⟨π.symm t, hc⟩, extend_zero v ⟨t, ht⟩]

/-- Forget the vanishing tensor coordinates and keep only the transverse indices. -/
def compress (N : ℕ+) (a : Occupation) :
    polarization N a ≃ₗ[ℂ] symmetric (Axis N) a where
  toFun v := ⟨fun i => v.val (embed i), fun π hπ i => v.property.2 π hπ (embed i)⟩
  invFun v := ⟨extend v, extend_mem v⟩
  left_inv v := by
    refine Subtype.ext (funext fun i => ?_)
    let w : symmetric (Axis N) a :=
      ⟨fun i => v.val (embed i), fun π hπ i => v.property.2 π hπ (embed i)⟩
    change extend w i = v.val i
    by_cases hi : i ∈ Set.range embed
    · obtain ⟨j, rfl⟩ := hi
      exact extend_embed w j
    rw [extend_zero w (outside hi), v.property.1 i (outside hi)]
  right_inv v := Subtype.ext (funext (extend_embed v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compress_apply (v : polarization N a) (i : Slot a → Axis N) :
    (compress N a v).val i = v.val (embed i) := rfl

theorem compress_V (g : H N) (v : polarization N a) :
    compress N a (V N a g v) = power a (W g) (compress N a v) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [compress_apply, V_apply, Degree.rotate_apply, power_apply, change_apply]
  symm
  refine Fintype.sum_of_injective embed embed_injective _ _ ?_ fun _ => rfl
  intro j hj
  rw [v.property.1 j (outside hj), mul_zero]

theorem character_eq (a : Occupation) (g : H N) :
    character a g = LinearMap.trace ℂ _ (power a (W g)) := by
  have h : (compress N a).conj (V N a g) = power a (W g) := by
    refine LinearMap.ext fun v => ?_
    change compress N a (V N a g ((compress N a).symm v)) = _
    rw [compress_V, LinearEquiv.apply_symm_apply]
  rw [← h, LinearMap.trace_conj']
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
