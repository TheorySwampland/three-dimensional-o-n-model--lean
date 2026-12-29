module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Weight

/-! Summing the remote angular terms and then integrating costs only the last hard slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

theorem far_sum (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (z t : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, Side.Sector.farLog S (1/128) (2*Potential.opening z j) t ≤
      256 * slope S (Potential.opening z m/2) t := by
  let a := Potential.opening z m/2
  let f (j : ℕ) (θ : ℝ) := farCharge (1/128) (2*Potential.opening z j) 1 θ *
    Inner.fullProfile S (exp t) θ
  have ha : 0 < a := half_pos (exp_pos _)
  have hi (j : ℕ) : IntegrableOn (f j) (Ioo 0 (π/2)) :=
    (Side.Sector.far_weight_integrable hs (by norm_num : (0:ℝ) < 1/128)
      (mul_pos two_pos (show 0 < Potential.opening z j from exp_pos _)) t).mono_set
        Ioo_subset_Ioc_self
  have hp : Ioo (0:ℝ) (π/2) ∩ Ioi a = Ioo a (π/2) := by
    ext θ
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ha.trans h.1,h.2⟩,h.1⟩⟩
  rw [slope_profile hs hf ha.le,← hp,← setIntegral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  unfold Side.Sector.farLog
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  refine setIntegral_mono_on (integrable_finsetSum _ (fun j _ => hi j))
    (((Side.Sector.fullProfile_integrable hs t).indicator measurableSet_Ioi).const_mul 256)
    measurableSet_Ioo ?_
  intro θ hθ
  simp only [f,←Finset.sum_mul]
  by_cases h : a < θ
  · rw [indicator_of_mem (show θ ∈ Ioi a from h)]
    exact mul_le_mul_of_nonneg_right (total_far z hθ.1 m)
      (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos _)
        ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))
  rw [indicator_of_notMem (show θ ∉ Ioi a from h),mul_zero,
    Finset.sum_eq_zero (fun j hj => far_below (Finset.mem_range.mp hj) (le_of_not_gt h)),zero_mul]


theorem shift_band (f : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    (∫ s in Potential.band k, f (t+s)) = ∫ s in Icc (t-k) (t+k), f s := by
  have hk : -(k:ℝ) ≤ k := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hl : t-k ≤ t+k := by linarith only [hk]
  rw [Potential.band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hk,
    intervalIntegral.integral_comp_add_left,← sub_eq_add_neg,
    intervalIntegral.integral_of_le hl,integral_Icc_eq_integral_Ioc]

theorem far_local (hs : StripEntropy S M) (hb : 0 < β) (t : ℝ) (k : ℕ) :
    IntegrableOn (fun s => Side.Sector.farLog S (1/128) β (t+s)) (Potential.band k) := by
  have hi := Side.Sector.far_integrable hs (by norm_num : (0:ℝ) < 1/128) hb (t-k) (t+k)
  have hk : -(k:ℝ) ≤ k := by linarith only [Nat.cast_nonneg (α := ℝ) k]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hk] : t-k ≤ t+k)] at hi
  rw [Potential.band,← intervalIntegrable_iff_integrableOn_Icc_of_le hk]
  have ht := hi.comp_add_left t
  rwa [show t-k-t = -(k:ℝ) by ring,add_sub_cancel_left] at ht

theorem far_total (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (z t : ℝ) (k m : ℕ) :
    ∑ j ∈ Finset.range m, (∫ s in Potential.band k,
      Side.Sector.farLog S (1/128) (2*Potential.opening z j) (t+s)) ≤
        256 * ∫ s in Potential.band k, slope S (Potential.opening z m/2) (t+s) := by
  have hi (j : ℕ) := far_local hs
    (mul_pos two_pos (show 0 < Potential.opening z j from exp_pos _)) t k
  rw [← integral_finsetSum _ (fun j _ => hi j),← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun j _ => hi j))
    ((slope_integrable hs (half_pos (exp_pos _)).le t k).const_mul _)
    (fun _ => far_sum hs hf z _ m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
