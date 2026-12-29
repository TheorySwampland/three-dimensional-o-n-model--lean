module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Test
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Each list of signs is valid on a closed set of input rows. The
first valid list in a finite enumeration gives a measurable selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test

open MeasureTheory

variable {ι : Type*} [Fintype ι] {k : ℕ}

theorem closed_dominates (s : Fin k → ι → Bool) :
    IsClosed {W : Fin k → ι → ℝ | Dominates W s} := by
  have hset : {W : Fin k → ι → ℝ | Dominates W s} =
      ⋂ a : Fin k → ℝ, {W : Fin k → ι → ℝ |
        (∑ i, |∑ j, a j * W j i|) ≤ ∑ j, |∑ i, (∑ l, a l * W l i) * sign (s j i)|} := by
    ext W
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Dominates]
  rw [hset]
  refine isClosed_iInter fun a => ?_
  have hc (i : ι) : Continuous fun W : Fin k → ι → ℝ => ∑ j, a j * W j i :=
    continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  refine isClosed_le (continuous_finsetSum _ fun i _ => (hc i).abs) ?_
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => (hc i).mul continuous_const).abs

theorem exists_measurable_test :
    ∃ select : (Fin k → ι → ℝ) → Fin k → ι → Bool,
      Measurable select ∧ ∀ W, Dominates W (select W) := by
  classical
  let E := Fintype.equivFin (Fin k → ι → Bool)
  let enum := Function.extend Fin.val E.symm (fun _ => fun _ _ => false)
  have henum : Function.Surjective enum := by
    intro s
    refine ⟨(E s).val,?_⟩
    exact (Fin.val_injective.extend_apply _ _ _).trans (E.symm_apply_apply s)
  have hP (W : Fin k → ι → ℝ) : ∃ n, Dominates W (enum n) := by
    obtain ⟨s,hs⟩ := exists_test W
    obtain ⟨n,rfl⟩ := henum s
    exact ⟨n,hs⟩
  have hm : Measurable fun W => Nat.find (hP W) :=
    measurable_find hP fun n => (closed_dominates (enum n)).measurableSet
  exact ⟨fun W => enum (Nat.find (hP W)),(measurable_of_countable enum).comp hm,
    fun W => Nat.find_spec (hP W)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Test
end
