module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Queries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate the enlarged renewal boxes by one greedy packing.
The retained proportion depends only on dimension and on the
fixed ratio of the two radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

variable {T : Type} {f : T → Space} {r : ℝ} {I : Finset T}

def Apart (f : T → Space) (r : ℝ) (i j : T) := 2*r < dist (f i) (f j)

theorem thin (hr : 0 < r) (h : (I : Set T).Pairwise (Apart f r)) :
    ∃ S ⊆ I, (S : Set T).Pairwise (Apart f (8*r)) ∧ I.card ≤ S.card * 39304 := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hi : I = ∅
    · subst I
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hi
    let B := I.filter fun j => dist (f i) (f j) ≤ 16*r
    have hb : B ⊆ I := filter_subset _ _
    have ho : i ∈ B := mem_filter.mpr ⟨hi,by rw [dist_self]; positivity⟩
    have hc : B.card ≤ 39304 := by
      have hd := Shield.Lattice.packing B f (z := f i) (by positivity : 0 ≤ 16*r) hr
        (fun _ hj => (mem_filter.mp hj).2) (fun _ hx _ hy he =>
          Classical.byContradiction fun hn => (not_le.mpr (h (hb hx) (hb hy) hn)) he)
      rw [mul_div_cancel_right₀ _ hr.ne'] at hd
      norm_num at hd
      exact_mod_cast hd
    have hl : I \ B ⊂ I := ⟨sdiff_subset,fun hx => (mem_sdiff.mp (hx hi)).2 ho⟩
    obtain ⟨S,hs,hd,hc'⟩ := ih _ hl (h.mono (show ((I \ B : Finset T) : Set T) ⊆ I from
      fun _ hx => sdiff_subset hx))
    have he (j) (hj : j ∈ S) : Apart f (8*r) i j := by
      obtain ⟨ha,hn⟩ := mem_sdiff.mp (hs hj)
      have hh := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨ha,h⟩))
      unfold Apart
      linarith only [hh]
    have hn : i ∉ S := fun hi => (mem_sdiff.mp (hs hi)).2 ho
    refine ⟨insert i S,insert_subset hi (hs.trans sdiff_subset),?_,?_⟩
    · rw [coe_insert,Set.pairwise_insert_of_notMem (show i ∉ (S : Set T) from hn)]
      exact ⟨hd,fun j hj => ⟨he j hj,by unfold Apart; rw [dist_comm]; exact he j hj⟩⟩
    rw [card_insert_of_notMem hn,← card_sdiff_add_card_eq_card hb]
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
