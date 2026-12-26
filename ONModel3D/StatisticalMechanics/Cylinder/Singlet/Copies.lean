module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Operator
import Mathlib.Tactic

/-! Evaluation on the scalar unit identifies copies of the trivial representation with singlets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

theorem eval_copies (β lead : ℝ) (N L : ℕ+) (p : Option Momentum) (I : Set ℝ) :
    Submodule.map (eval (Wave N L)).toLinearMap (copies β lead L (action N) p I) =
      singlets β lead N L p I := by
  unfold copies singlets
  rw [Submodule.map_span]
  congr 1
  apply Set.ext
  intro f
  constructor
  · rintro ⟨F, ⟨E, hE, hF⟩, rfl⟩
    exact ⟨fun g s t h => hF.1 g s t h unit, (hF.2 unit).2, E, hE, (hF.2 unit).1⟩
  · rintro ⟨hr, hp, E, hE, hf⟩
    refine ⟨(eval (Wave N L)).symm f, ⟨E, hE, ?_⟩, (eval (Wave N L)).apply_symm_apply _⟩
    refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
    · intro g s t h x
      simp only [action_apply, eval_symm_apply, ContinuousMap.smul_apply, hr g s t h]
    · exact Vacuum.mem_eigenspace.mp
        (Submodule.smul_mem _ (x 0) (Vacuum.mem_eigenspace.mpr hf))
    · intro k hk i s
      simp only [eval_symm_apply, ContinuousMap.smul_apply, smul_eq_mul, hp k hk i s]
      exact mul_left_comm _ _ _

/-- Evaluation is a linear equivalence for every energy set and momentum block. -/
def copiesEquiv (β lead : ℝ) (N L : ℕ+) (p : Option Momentum) (I : Set ℝ) :
    copies β lead L (action N) p I ≃ₗ[ℂ] singlets β lead N L p I :=
  ((eval (Wave N L)).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ (eval_copies β lead N L p I))

theorem count {u v : ℝ} {m : ℕ}
    (hc : WindowCount β ρ lead 0 L (action N) p u v)
    (hs : HasSum (fun a : {a : Occupation // MatchesMomentum p a ∧
      frequency a ∈ Set.Ioo u v} => multiplicity (action N) a.val) m) :
    let W := singlets β lead N L p {E : ℝ | L.val * E ∈ Set.Ioo u v}
    Module.Finite ℂ W ∧ Module.finrank ℂ W = m := by
  have hI : {E : ℝ | L.val * E - shift ρ 0 L ∈ Set.Ioo u v} =
      {E : ℝ | L.val * E ∈ Set.Ioo u v} := by
    have sh : shift ρ 0 L = 0 := zero_div _
    rw [sh]
    simp
  unfold WindowCount at hc
  rw [hI] at hc
  let e := copiesEquiv β lead N L p {E : ℝ | L.val * E ∈ Set.Ioo u v}
  have := hc.1
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (hc.2.unique hs)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
