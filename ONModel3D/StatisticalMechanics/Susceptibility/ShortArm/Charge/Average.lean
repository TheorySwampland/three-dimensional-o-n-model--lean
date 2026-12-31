module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge.Record
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Score.Contact
import Mathlib.Tactic

/-! Summing over exterior records turns the comparison factor into
an increment of the expected size of the boundary cluster. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge

open ExternalField
open ShortArm.Flag (bonds)
open Cut (count mass outer contacts)
open Score (average)

variable {N : ℕ+} {β : ℝ} {a : Fin N} {R r t : ℕ} {w : Profile N}

theorem lower (hβ : 0 ≤ β) (ht : t ≤ r) (hr : r ≤ R) :
    average β a R w t * LeeYang.partition (action β (box R) w 0) ≤
      ∑ D ∈ (outer (box R) (box r)).powerset,
        mass β a (box R) w (outer (box R) (box r)) D (test β a r (count r t)) := by
  have hi : box r ⊆ box R := fun _ h =>
    PhaseDiagram.Decay.Radial.mem_box_iff.mpr ((PhaseDiagram.Decay.Radial.mem_box_iff.mp h).trans hr)
  have hh := Score.split (β := β) (a := a) (w := w) (ψ := fun _ => 1)
    continuous_const (Score.outer_sub (box R) (box r)) (Flag.bonds_mono hi)
    (Score.disjoint ..) (fun _ => 1) (count r t)
  simp only [one_mul] at hh
  rw [average,← Score.normalize]
  exact (Score.mono hβ continuous_const (fun _ => zero_le_one)
    (fun A _ => Cut.count_inner ht hr A)).trans_eq hh

theorem increment (hβ : 0 ≤ β) (ht : t ≤ r) (hr : r ≤ R) {C ε : ℝ} (hc : 0 ≤ C)
    (hs : ∀ D ⊆ outer (box R) (box r),
      let B := outer (box R) (box r)
      mass β a (box R) w B D (test β a r (count r t)) ≤
        (C * contacts R r D + ε) * mass β a (box R) w B D (fun _ => 1)) :
    average β a R w t ≤ C * (average β a R w (r+1) - average β a R w r) + ε := by
  let B := outer (box R) (box r)
  let m := fun D => mass β a (box R) w B D (fun _ => 1)
  let Z := LeeYang.partition (action β (box R) w 0)
  have hz : 0 < Z := LeeYang.partition_pos (Mixed.continuous_action _ _ _ _)
  have hZ : ∑ D ∈ B.powerset, m D = Z := by
    simpa only [one_mul] using!
      Cut.total_mass β a w B (F := fun _ : Pattern N (box R) => 1) continuous_const
  have hsum : ∑ D ∈ B.powerset, (C * contacts R r D + ε) * m D =
      C * ∑ D ∈ B.powerset, (contacts R r D : ℝ) * m D + ε * Z := by
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hZ]
  apply le_of_mul_le_mul_right _ hz
  refine (lower hβ ht hr).trans ((Finset.sum_le_sum
    (fun D hD => hs D (Finset.mem_powerset.mp hD))).trans ?_)
  rw [hsum,add_mul,mul_assoc C]
  exact add_le_add (mul_le_mul_of_nonneg_left (Score.difference hβ a R r w) hc) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Charge
