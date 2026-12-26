module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Tensor
import Mathlib.Tactic

/-! Invariant transverse tensors describe the restriction multiplicity of the trivial type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Fixed by the full stabilizer, including the transverse reflections. -/
def Fixed (v : Tensor N J) : Prop := ∀ g : Restriction.H N, v = rotate g.val v

theorem polarization_smul {v : Tensor N (Slot a)} (hv : IsPolarization a v) (c : ℂ) :
    IsPolarization a (c • v) := by
  constructor
  · intro i hi
    rw [Pi.smul_apply, hv.1 i hi, smul_zero]
  · intro π hπ i
    rw [Pi.smul_apply, Pi.smul_apply, hv.2 π hπ i]

theorem eval_branching (N : ℕ+) (a : Occupation) :
    Submodule.map (eval (Tensor N (Slot a))).toLinearMap (branchingSpace (action N) a) =
      Submodule.span ℂ {v | IsPolarization a v ∧ Fixed v} := by
  unfold branchingSpace
  rw [Submodule.map_span]
  congr 1
  apply Set.ext
  intro v
  constructor
  · rintro ⟨F, ⟨hp, hf⟩, rfl⟩
    exact ⟨hp unit, fun g => hf g.val g.property unit⟩
  · rintro ⟨hp, hf⟩
    refine ⟨(eval _).symm v, ⟨?_, ?_⟩, (eval _).apply_symm_apply _⟩
    · exact fun x => polarization_smul hp (x 0)
    · intro g hg x
      rw [action_apply, eval_symm_apply, Degree.rotate_smul]
      exact congrArg ((x 0) • ·) (hf ⟨g, hg⟩)

theorem multiplicity_eq (N : ℕ+) (a : Occupation) :
    multiplicity (action N) a =
      Module.finrank ℂ (Submodule.span ℂ
        {v : Tensor N (Slot a) | IsPolarization a v ∧ Fixed v}) := by
  rw [← eval_branching]
  exact ((eval (Tensor N (Slot a))).submoduleMap (branchingSpace (action N) a)).finrank_eq

theorem multiplicity_of_basis {v : Tensor N (Slot a)} (hv : v ≠ 0)
    (hp : IsPolarization a v) (hf : Fixed v)
    (hs : ∀ w : Tensor N (Slot a), IsPolarization a w → Fixed w → ∃ c : ℂ, c • v = w) :
    multiplicity (action N) a = 1 := by
  have h : Submodule.span ℂ {w : Tensor N (Slot a) | IsPolarization a w ∧ Fixed w} =
      Submodule.span ℂ {v} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro w ⟨hp', hf'⟩
      exact Submodule.mem_span_singleton.mpr (hs w hp' hf')
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨hp, hf⟩)
  rw [multiplicity_eq, h, finrank_span_singleton hv]

theorem multiplicity_zero (N : ℕ+) : multiplicity (action N) 0 = 1 := by
  have : IsEmpty (Slot 0) := ⟨fun t => Fin.elim0 t.2⟩
  let v : Tensor N (Slot 0) := fun _ => 1
  refine multiplicity_of_basis (v := v) ?_ ?_ ?_ ?_
  · intro h
    exact one_ne_zero (congrFun h isEmptyElim)
  · exact ⟨fun _ ⟨t, _⟩ => isEmptyElim t, fun _ _ _ => rfl⟩
  · exact fun g => (rotate_empty g.val v).symm
  · intro w _ _
    refine ⟨w isEmptyElim, ?_⟩
    funext i
    change w isEmptyElim * 1 = w i
    rw [mul_one]
    exact congrArg w (Subsingleton.elim _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
