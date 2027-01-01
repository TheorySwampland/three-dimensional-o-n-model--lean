module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Field.Cut.Term


/-! All retained centers outside the inner sheet have their entire old support in the exterior. The exterior multiplier is exact at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut

open Finset PowerSeries WordJet WordJet.Refine UniqueCFT.Report Reference Marginal
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance hiding weight
open Update (Layers)
open Meet.Taylor (table)
open Word.Survey (Sheet)
open Real (exp)
open scoped Classical

variable {A : Type} {k N n r : ℕ} {D δ : ℝ}
    {H : ℕ → Layers A}

def outside (H : ℕ → Layers A) (N : ℕ) (y : Word A (4*N)) :=
  energySeries H (4*N) y - total H N (4*N/16) y

theorem outside_zero (H : ℕ → Layers A) (N : ℕ) (y : Word A (4*N)) :
    constantCoeff (outside H N y) = 0 := by
  rw [outside,map_sub,energy_zero,total_zero,sub_zero]

theorem tick_inside (H : ℕ → Layers A) (y : Word A (4*N)) (j : ℕ) (u : ↥(box N)) :
    Node.tick (H j) (4*N) y u.val = coeff (j+1) (term H N (4*N/16) u y) := by
  rw [Node.tick_mem _ _ (Critical.Cut.box_subset (by omega : N ≤ 3*(4*N)/4) u.property),
    term,clause_succ]
  have aux (n : ℕ) (hn : n = 4*N/16)
      (h : StatisticalMechanics.move u.val (box n) ⊆ box (4*N)) :
      partialWord (H j) (4*N/16) (crop (energy_support le_rfl
        (Critical.Cut.box_subset (by omega : N ≤ 3*(4*N)/4) u.property)) y) =
        partialWord (H j) n (crop h y) := by subst n; rfl
  exact aux _ (min_self _) _

theorem outside_coeff (H : ℕ → Layers A) (N : ℕ) (y : Word A (4*N)) (j : ℕ) :
    coeff (j+1) (outside H N y) =
      ∑ v ∈ box (3*(4*N)/4) \ box N, Node.tick (H j) (4*N) y v := by
  rw [outside,map_sub,energy_succ,Node.tick_sum,total,map_sum,
    sum_sdiff_eq_sub (Critical.Cut.box_subset (by omega : N ≤ 3*(4*N)/4)),
    ← sum_coe_sort (box N)]
  exact congrArg (_ - ·) (sum_congr rfl fun u _ => (tick_inside H y j u).symm)

theorem same (H : ℕ → Layers A) (N : ℕ) (y z : Word A (4*N))
    (he : curtain N y = curtain N z) :
    outside H N y = outside H N z := by
  ext j
  cases j with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      outside_zero,outside_zero]
  | succ j =>
    rw [outside_coeff,outside_coeff]
    refine sum_congr rfl fun v hv => ?_
    obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hv
    rw [Node.tick_mem _ _ h₀,Node.tick_mem _ _ h₀]
    refine congrArg (partialWord _ _) (funext fun i => ?_)
    let a := atSite (energy_support le_rfl h₀) i
    have ha : a.val ∉ box (N/2) := by
      intro hi
      have hh : v+i.val ∈ box (N/2) := hi
      exact h₁ (by
        simpa only [add_neg_cancel_right] using
          add_inside hh (neg_inside i.property) (by omega : N/2+4*N/16 ≤ N))
    exact congrFun he ⟨a,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Field.Cut
end
