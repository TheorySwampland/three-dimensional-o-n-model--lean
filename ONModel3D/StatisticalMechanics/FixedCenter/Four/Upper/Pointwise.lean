module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Combine

/-! The complete two-site estimate for an arbitrary observation outcome. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (q : Control d u h M z t L)
include q

theorem Control.pointwise {σ U V E F : ℝ} (hs : 0 < σ)
    (hn : Normal d.K U V) (hg : Groups d.K M L E F) :
    expense h t M d ≤ L ^ 80 *
      allowance (Fintype.card I) h t M z σ U V E F (∑ i, d.A i)
        (tail M d.x) (samplingError h d) := by
  obtain ⟨g, a, _, hga, hu, hv⟩ := hn
  obtain ⟨b, he, hf⟩ := Groups.bins (d := d) hg
  have hU := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (g i j)).trans hu
  have hV := (Finset.sum_nonneg fun i _ => sq_nonneg (a i)).trans hv
  have hE := (Finset.sum_nonneg fun i _ => b.power_nonneg i).trans he
  have hF := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (b.defect i j)).trans hf
  have hA := Finset.sum_nonneg (s := Finset.univ) fun i _ => q.basic.A_nonneg i
  have hX := tail_nonneg M d.x
  have ht := q.tpos
  have hm := q.Mpos
  have hz := q.zpos
  have hh := q.hpos
  rw [expense, mul_add, allowance_eq, samplingError]
  refine q.combine (by positivity) (by positivity)
    (Finset.sum_nonneg fun i _ => q.sample.eps_nonneg i)
    (mul_nonneg hh.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (q.basic.K_nonneg i j) (q.sample.delta_nonneg i j))) ?_ q.diagonal_sum ?_
  · unfold pairBudget
    exact ((((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity)))
  · have h₁ := (total_mono hh.le fun i j => b.pair q hs i j (hga i j)).trans
      (b.majorant_total q hs hu hv he hf)
    exact q.sampled.trans (mul_le_mul_of_nonneg_left (add_le_add_left h₁ _) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
