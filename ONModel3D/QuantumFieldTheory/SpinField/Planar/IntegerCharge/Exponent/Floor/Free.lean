module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Cut.Volume

/-! Bound every intersection term by its free-state four-point
reading before exhausting the graph. This keeps a single finite
overlap bound throughout the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open Filter NonGaussian Bridge Scaling.Collision
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics (free_unique eventually_subset_box)

variable {ν : State}

private theorem overlap_le (hν : IsFreeBoundaryState betaChi ν)
    {Λ : Finset Site} (a b c d : ↥Λ) :
    let g := freeGraph betaChi_pos.le Λ
    ∑ x : ↥Λ, pairResponse g 1 a b x * pairResponse g 1 c d x ≤
      ∑ x ∈ Λ, Bridge.fourPoint ν x x a.val b.val * Bridge.fourPoint ν x x c.val d.val := by
  dsimp only
  rw [← Finset.sum_coe_sort Λ]
  refine Finset.sum_le_sum fun x _ => ?_
  have h (i j : ↥Λ) :
      pairResponse (freeGraph betaChi_pos.le Λ) 1 i j x ≤
        Bridge.fourPoint ν x.val x.val i.val j.val :=
    (Growth.Stop.Cut.pair_le hν i j x).trans_eq (fourPoint_swap ν _ _ _ _)
  exact mul_le_mul (h a b) (h c d) (pairResponse_nonneg _ zero_le_one _ _ _)
    ((pairResponse_nonneg _ zero_le_one _ _ _).trans (h a b))

theorem free (hν : IsFreeBoundaryState betaChi ν) (a b c d : Site) {U : ℝ}
    (hs : ∀ Λ : Finset Site,
      ∑ x ∈ Λ, Bridge.fourPoint ν x x a b * Bridge.fourPoint ν x x c d ≤ U) :
    twoPoint ν (b-a) * twoPoint ν (d-c) ≤ Bridge.fourPoint ν a c b d + U := by
  have hl := (tendsto_freeResponse betaChi_pos.le eventually_subset_box a b).mul
    (tendsto_freeResponse betaChi_pos.le eventually_subset_box c d)
  have hr := (tendsto_fourPoint betaChi_pos.le eventually_subset_box a c b d).add_const U
  rw [← free_unique hν free_at_chi] at hl hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_subset_box {a,b,c,d}] with n hn
  have ha : a ∈ box n := hn (by simp)
  have hb : b ∈ box n := hn (by simp)
  have hc : c ∈ box n := hn (by simp)
  have hd : d ∈ box n := hn (by simp)
  have he := finite (freeGraph betaChi_pos.le (box n)) ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  rw [freeGraph_fourPoint] at he
  rw [freeResponse,dite_eq_left ⟨ha,hb⟩,freeResponse,dite_eq_left ⟨hc,hd⟩]
  exact he.trans (add_le_add le_rfl ((overlap_le hν _ _ _ _).trans (hs (box n))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
