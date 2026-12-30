module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region

/-! Rewrite the truncated energy as the sum of translates of
one bounded word, including the exact convention at the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset
open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine child group grid index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open scoped Classical

variable {P : Precision} {A : Type} {m s a N n r : ℕ} {v i : Site}
    {f : ∀ r, Word A r → ℝ}

def cellValue (P : Precision) (f : ∀ r, Word A r → ℝ) (s : ℕ) (x : Word A n) (v : Site) :=
  if h : StatisticalMechanics.move v (box s) ⊆ box n then trimmed P f s (crop h x) else 0

theorem center_cost (P : Precision) (f : ∀ r, Word A r → ℝ) (hs : s ≤ n/16)
    (x : Word A n) (hv : v ∈ box (3*n/4)) :
    cellValue P f s x v =
      ∑ j : ↥(range (n/16+1)), stub P f s j.val
        (energy_word (energy_support (Nat.lt_succ_iff.mp (mem_range.mp j.property)) hv) x) := by
  rw [cellValue,dite_eq_left (energy_support hs hv),trimmed,partialWord]
  let e : ↥(range (s+1)) → ↥(range (n/16+1)) := fun j =>
    ⟨j.val,range_mono (Nat.succ_le_succ hs) j.property⟩
  have he : Function.Injective e := fun i j h => Subtype.ext (congrArg (fun u : ↥(range (n/16+1)) => u.val) h)
  refine sum_of_injOn e he.injOn (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun j _ hj => ?_) (fun j _ => ?_)
  · have ht : ¬ j.val ≤ s := fun h =>
      hj ⟨⟨j.val,mem_range.mpr (Nat.lt_succ_iff.mpr h)⟩,mem_coe.mpr (mem_univ _),Subtype.ext rfl⟩
    exact ite_eq_right ht
  · have hj := Nat.lt_succ_iff.mp (mem_range.mp j.property)
    have ht : (e j).val ≤ s := hj
    rw [stub,ite_eq_left ht]
    rfl

theorem energy_cells (P : Precision) (f : ∀ r, Word A r → ℝ) (hs : s ≤ n/16) (x : Word A n) :
    energy (stub P f s) n x = ∑ v ∈ box (3*n/4), cellValue P f s x v := by
  rw [energy,sum_comm,← sum_coe_sort (box (3*n/4))]
  exact sum_congr rfl fun v _ => (center_cost P f hs x v.property).symm

theorem cell_agrees (P : Precision) (f : ∀ r, Word A r → ℝ) (h : a+s ≤ m)
    (hv : v ∉ box m) {x y : Word A n}
    (he : ∀ i : ↥(box n), i.val ∉ box a → x i = y i) :
    cellValue P f s x v = cellValue P f s y v := by
  unfold cellValue
  split
  · rename_i ht
    refine congrArg (trimmed P f s) (funext fun j => he (atSite ht j) ?_)
    intro hj
    have hu : v+j.val ∈ box a := hj
    exact hv (by simpa only [add_neg_cancel_right] using add_inside hu (neg_inside j.property) h)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
