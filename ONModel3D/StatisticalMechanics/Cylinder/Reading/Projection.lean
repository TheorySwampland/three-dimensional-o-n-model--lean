module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Definition
import Mathlib.Tactic

/-! The transverse projection is continuous and intertwines stabilizer rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

theorem cut_add (x y : SpinSpace N) : cut (x + y) = cut x + cut y := rfl

theorem cut_sub (x y : SpinSpace N) : cut (x - y) = cut x - cut y := rfl

theorem cut_smul (a : ℝ) (x : SpinSpace N) : cut (a • x) = a • cut x := rfl

theorem cut_pack (x : Rotor.Field N) (b : ℝ) : cut (Chart.pack (x,b)) = x :=
  funext fun i => Chart.pack_axis x b i

theorem cut_orthogonal (g : H N) (x : SpinSpace N) :
    cut (orthogonal g.val x) = ZeroMode.rotate g (cut x) := by
  let _ : Unique {i : Fin N // ¬0 < i} :=
    ⟨⟨⟨0, lt_irrefl _⟩⟩, fun i => Subtype.ext (le_antisymm (le_of_not_gt i.property)
      (Fin.zero_le _))⟩
  funext i
  change (g.val.val *ᵥ (fun j => x j)) i.val = _
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < i),
    Fintype.sum_unique (ι := {i : Fin N // ¬0 < i})]
  change _ + g.val.val i.val 0 * x 0 = _
  rw [Restriction.col_zero, ite_eq_right i.property.ne', zero_mul, add_zero]
  rfl

theorem continuous_cut (N : ℕ+) : Continuous (cut (N := N)) :=
  continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i.val

theorem continuous_flatten (N : ℕ+) : Continuous (flatten (N := N)) := by
  apply continuous_pi
  rintro (i | i)
  · exact (continuous_apply i).comp ((continuous_cut N).comp continuous_fst)
  · exact (continuous_apply i).comp ((continuous_cut N).comp continuous_snd)

theorem continuous_proj (N : ℕ+) (S : Finset Label) : Continuous (proj (N:=N) (S:=S)) :=
  ((continuous_cut N).comp continuous_fst).prodMk <| continuous_pi fun k =>
    let h := (continuous_apply k).comp continuous_snd
    ((continuous_flatten N).comp h.fst).prodMk ((continuous_flatten N).comp h.snd)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
