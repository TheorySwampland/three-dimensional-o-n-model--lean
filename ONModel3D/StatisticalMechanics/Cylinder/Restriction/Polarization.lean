module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Cyclic
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Tensor
import Mathlib.Tactic

/-! The tensor and equivariance constraints in the definition
of branching are linear. Evaluation on a cyclic vector takes the
entire multiplicity space injectively into the polarization space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}

def polarization (N : ℕ+) (a : Occupation) : Submodule ℂ (Tensor N (Slot a)) where
  carrier := {v | IsPolarization a v}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' {x y} hx hy := by
    constructor
    · intro i hi
      simp only [Pi.add_apply, hx.1 i hi, hy.1 i hi, add_zero]
    intro π hp i
    rw [Pi.add_apply, Pi.add_apply, hx.2 π hp i, hy.2 π hp i]
  smul_mem' c x hx := by
    constructor
    · intro i hi
      simp only [Pi.smul_apply, hx.1 i hi, smul_zero]
    intro π hp i
    rw [Pi.smul_apply, Pi.smul_apply, hx.2 π hp i]

theorem mem_polarization {a : Occupation} {v : Tensor N (Slot a)} :
    v ∈ polarization N a ↔ IsPolarization a v := Iff.rfl

variable {a : Occupation} {F : Carrier d →ₗ[ℂ] Tensor N (Slot a)}

theorem mem_branching : F ∈ branchingSpace R a ↔
    (∀ x, F x ∈ polarization N a) ∧ ∀ g : H N, ∀ x, F (R g.val x) = rotate g.val (F x) := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem f hf => exact ⟨hf.1,fun g => hf.2 g.val g.property⟩
    | zero => exact ⟨fun _ => Submodule.zero_mem _, fun g _ => (Degree.rotate_zero g.val).symm⟩
    | add f g _ _ hf hg =>
      refine ⟨fun x => Submodule.add_mem _ (hf.1 x) (hg.1 x),fun u x => ?_⟩
      rw [LinearMap.add_apply, LinearMap.add_apply, hf.2, hg.2, Degree.rotate_add]
    | smul c f _ hf =>
      refine ⟨fun x => Submodule.smul_mem _ _ (hf.1 x),fun u x => ?_⟩
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2, Degree.rotate_smul]
  exact fun h => Submodule.subset_span ⟨h.1,fun g hg => h.2 ⟨g,hg⟩⟩

def evaluation (R : Action N d) (a : Occupation) (x : Carrier d) :
    branchingSpace R a →ₗ[ℂ] polarization N a where
  toFun f := ⟨f.val x,(mem_branching.mp f.property).1 x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluation_injective {x : Carrier d} (hx : orbit R x = ⊤) (a : Occupation) :
    Function.Injective (evaluation R a x) := by
  intro f g h
  have he : f.val x = g.val x := congrArg Subtype.val h
  refine Subtype.ext (LinearMap.ext fun y => ?_)
  have hy : y ∈ orbit R x := hx.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,rfl⟩ := hv
    rw [(mem_branching.mp f.property).2, (mem_branching.mp g.property).2, he]
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

theorem bound (hR : IsType R) (a : Occupation) :
    multiplicity R a ≤ Module.finrank ℂ (polarization N a) := by
  obtain ⟨x,hx⟩ := cyclic hR
  exact LinearMap.finrank_le_finrank_of_injective (evaluation_injective hx a)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
