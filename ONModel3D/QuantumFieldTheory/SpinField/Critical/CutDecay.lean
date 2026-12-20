module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Joint
import Mathlib.Analysis.SpecificLimits.Normed

/-! A single strict cut inequality gives geometric decay in blocks
of width r+1. The sums over successive shells are then summable.
Conversely a nonsummable two-point function gives a linear lower
bound at every radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {β : ℝ} {r : ℕ}

theorem Bound.block_decay (h : Bound β ν) (hb : 0 ≤ β)
    (r m : ℕ) {b : Site} (hx : b ∉ box (m*(r+1))) :
    spinTwoPoint ν b ≤ ratio β ν r ^ m := by
  induction m generalizing b with
  | zero => rw [pow_zero]; exact (le_abs_self _).trans (abs_spinTwoPoint_le_one ν b)
  | succ m ih =>
    rw [Nat.succ_mul] at hx
    have ho : b ∉ box r := fun hh => hx (box_subset (by omega) hh)
    rw [pow_succ']
    refine h.step hb ho fun x hx' => ih ?_
    intro hk
    apply hx
    rw [mem_box_norm,Nat.cast_add]
    refine (norm_le_norm_sub_add b x).trans (add_le_add ?_ (mem_box_norm.mp hx'))
    rw [norm_sub_rev]
    exact mem_box_norm.mp hk

private theorem summable_blockCard {θ : ℝ} (ht : 0 ≤ θ) (hθ : θ < 1) (q : ℕ) :
    Summable (fun m : ℕ => ((box ((m+1)*q)).card : ℝ) * θ^m) := by
  let u := 2 * (q:ℝ)
  let v := u + 1
  have hs (n : ℕ) := summable_pow_mul_geometric_of_norm_lt_one n
    (by rw [Real.norm_of_nonneg ht]; exact hθ : ‖θ‖ < 1)
  refine ((((hs 3).mul_left (u^3)).add ((hs 2).mul_left (3*u^2*v))).add
    (((hs 1).mul_left (3*u*v^2)).add ((hs 0).mul_left (v^3)))).congr fun m => ?_
  rw [Pressure.box_card]
  push_cast
  unfold v u
  ring

theorem Bound.summable (h : Bound β ν) (hb : 0 ≤ β) (hr : ratio β ν r < 1) :
    Summable (spinTwoPoint ν) := by
  let q := r+1
  let θ := ratio β ν r
  let X (m : ℕ) := susceptibility ν (m*q)
  let W (m : ℕ) := ((box ((m+1)*q)).card:ℝ) * θ^m
  have ht : 0 ≤ θ := ratio_nonneg hb h.nonneg r
  have hw : Summable W := summable_blockCard ht hr q
  have hd (m : ℕ) : X (m+1) - X m ≤ W m := by
    have hsub := box_subset (Nat.mul_le_mul_right q (Nat.le_succ m))
    have he := Finset.sum_sdiff (f := spinTwoPoint ν) hsub
    change ∑ x ∈ box ((m+1)*q) \ box (m*q), spinTwoPoint ν x + X m = X (m+1) at he
    rw [← he,add_sub_cancel_right]
    refine (Finset.sum_le_card_nsmul _ _ (θ^m) fun x hx =>
      h.block_decay hb r m (Finset.mem_sdiff.mp hx).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (pow_nonneg ht m)
  apply summable_of_sum_le (c := (∑' m, W m) + X 0) h.nonneg
  intro S
  obtain ⟨m,hm⟩ := (box_tendsto.eventually (eventually_ge_atTop S)).exists
  have hle : S ⊆ box (m*q) :=
    Finset.Subset.trans hm (box_subset (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hle fun x _ _ => h.nonneg x).trans ?_
  have hh := (Finset.sum_le_sum (s := Finset.range m) (fun k _ => hd k)).trans
    (hw.sum_le_tsum _ fun k _ => by unfold W; positivity)
  rw [Finset.sum_range_sub] at hh
  exact sub_le_iff_le_add.mp hh

theorem Bound.linear (h : Bound β ν) (hb : 0 < β) (hs : ¬ Summable (spinTwoPoint ν))
    (R : ℕ) : (N:ℝ) / (12 * Real.exp 2 * β) * R ≤ susceptibility ν R :=
  linear_lower hb h.nonneg (fun _ => le_of_not_gt (fun hr => hs (h.summable hb.le hr))) R

theorem strict_ratio_of_summable (hb : 0 < β) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    (hs : Summable (spinTwoPoint ν)) : ∃ r, ratio β ν r < 1 := by
  by_contra! hh
  let c := (N:ℝ) / (12 * Real.exp 2 * β)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨R,hR⟩ := exists_nat_gt ((∑' x, spinTwoPoint ν x) / c)
  have ht := (linear_lower hb hg hh R).trans (hs.sum_le_tsum (box R) fun x _ => hg x)
  rw [div_lt_iff₀ hc,mul_comm] at hR
  exact hR.not_ge ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
