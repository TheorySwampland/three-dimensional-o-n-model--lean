module

public import ONModel3D.StatisticalMechanics.Susceptibility.Common
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! A two-point reading outside the smaller box, after neutrality/tile.md (2).
The cut of the larger box has ratio at least one by nonsummability.
Maximizing over its endpoints works also when the spontaneous moment is positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed

open Filter Finset PhaseDiagram
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad rad_axis mem_box_iff natAbs_le_rad)
open QuantumFieldTheory.SpinField.Critical.Cut (ratio crossing mass edgeSum crossing_ends)

variable {N : ℕ+} {β B : ℝ} {R : ℕ}

theorem exterior (hN : 2 ≤ N.val) (hd : β ∈ divergenceSet N) (hB : β ≤ B) (hR : 1 ≤ R) :
    ∃ y ∉ box R, 1 ≤ 22464 * B * Real.exp 2 * (R : ℝ) ^ 2 *
      (spinTwoPoint (isotropicState N β) y / N) := by
  let ν := isotropicState N β
  have hβ := hd.1
  have hb := Threshold.isotropic_bound hN hβ
  have hn := ((Threshold.unbounded_iff hN).mp ((Common.divergence_iff hN).mp hd)).2
  have hr : 1 ≤ ratio β ν (2*R) := le_of_not_gt fun h => hn (hb.summable hβ.le h)
  let A := box (2*R + 1) \ box R
  have hA : A.Nonempty := by
    refine ⟨axis (2*R+1), mem_sdiff.mpr ?_⟩
    rw [mem_box_iff, mem_box_iff, rad_axis]
    omega
  obtain ⟨y, hy, hm⟩ := exists_max_image A (spinTwoPoint ν) hA
  refine ⟨y, (mem_sdiff.mp hy).2, ?_⟩
  have hy0 : 0 ≤ spinTwoPoint ν y := hb.nonneg _
  have hu (z : Site) (hz : z ∈ box (2*R+1)) (he : ∃ k, 2*R ≤ (z k).natAbs) :
      spinTwoPoint ν z ≤ spinTwoPoint ν y := by
    obtain ⟨k, hk⟩ := he
    refine hm z (mem_sdiff.mpr ⟨hz, fun h => ?_⟩)
    have := (hk.trans (natAbs_le_rad z k)).trans (mem_box_iff.mp h)
    omega
  have hm' : mass ν (2 * R) ≤ 1404 * ((2*R : ℕ) : ℝ) ^ 2 * (2 * spinTwoPoint ν y) := by
    have h1 : mass ν (2*R) ≤ (crossing (box (2*R))).card • (2 * spinTwoPoint ν y) := by
      refine sum_le_card_nsmul _ _ _ fun e he => ?_
      obtain ⟨_, h1, h2⟩ := Decay.Current.mem_crossing_box he
      rw [edgeSum, sub_zero, sub_zero, two_mul]
      exact add_le_add (hu _ (crossing_ends he).1 h1) (hu _ (crossing_ends he).2 h2)
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Decay.Current.crossing_box_card (by omega))
      (by positivity))
  have hB0 := hβ.trans_le hB
  have hc : 2 * β * Real.exp 2 / (N : ℝ) ≤ 2 * B * Real.exp 2 / N := by gcongr
  refine hr.trans ((mul_le_mul hc hm' (QuantumFieldTheory.SpinField.Critical.Cut.mass_nonneg
    hb.nonneg _) (by positivity)).trans_eq ?_)
  unfold ν
  push_cast
  ring

theorem periodic (hN : 2 ≤ N.val) (hd : β ∈ divergenceSet N) (hB : β ≤ B) (hR : 1 ≤ R) :
    ∃ y : Site, ∀ᶠ k : ℕ in atTop,
      dyadicProjection k y ∉ (box R).image (dyadicProjection k) ∧
      1 ≤ 22464 * B * Real.exp 2 * (R : ℝ) ^ 2 *
        (2 * spinTwoPoint (torusState N β (dyadicProjection k)) y / N) := by
  obtain ⟨y, hy, hm⟩ := exterior hN hd hB hR
  let c := 22464 * B * Real.exp 2 * (R : ℝ) ^ 2
  have hl := tendsto_periodic_of_two_le hN hd.1 (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  have ht := ((((continuous_spinTwoPoint N y).tendsto _).comp hl).div_const (N : ℝ)).const_mul c
  have hhalf : 1 / 2 < c * (spinTwoPoint (isotropicState N β) y / N) := by
    exact (by norm_num : (1 : ℝ) / 2 < 1).trans_le hm
  refine ⟨y, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hhalf), eventually_injOn_dyadic (insert y (box R))]
    with k hk hi
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨x, hx, he⟩ := mem_image.mp h
    exact hy ((hi (mem_insert_of_mem hx) (mem_insert_self _ _) he) ▸ hx)
  · change 1 / 2 < c * (spinTwoPoint (torusState N β (dyadicProjection k)) y / N) at hk
    unfold c at hk
    rw [mul_div_assoc (2 : ℝ)]
    linarith only [hk]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Seed
end
