module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Induction.Step
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! From a uniform estimate on the bounded tests, recover the full
sixth-norm estimate with the same two-point normalization. The two
recursive calls both decrease the difference of the radii. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Odd (count count_pos width width_ge radius_bound)
open Planar.Scaling
open scoped Topology ENNReal

variable {β : ℝ} [NonGaussian.IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Resolves.controlled (hh : Resolves β ν) (hν : Thermal.Detect.Row β ν)
    (ha : Determinant.AxialPower β) :
    ∃ A > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, r ≤ s → Control β ν A r s := by
  obtain ⟨G,hg⟩ := Direction.growth hν.free ha
  obtain ⟨C,hC,hc⟩ := Thermal.Detect.Displacement.Odd.price_of_twist Planar.Current.bounded_twist
  obtain ⟨d,hd,hw⟩ := Induction.choose_width C G
  have hp := count_pos d
  obtain ⟨k,U,hk⟩ := hh (1 / (4 * count d ^ 2)) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.mp hk
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * (3 * rate * width d) * (G * (3:ℝ)^(7/4:ℝ)))
  let b := max m (max k (8 * width d))
  have hb : 8 * width d ≤ b := (le_max_right ..).trans (le_max_right ..)
  have hb' : k ≤ b := (le_max_left ..).trans (le_max_right ..)
  have ht := hm.le.trans (Nat.cast_le.mpr (show m ≤ b from le_max_left ..))
  let J := Real.sqrt (2*C) * (G * (b:ℝ)^(7/4:ℝ))
  let A := max U (J+1)
  have hJ : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hg.pos.le (by positivity))
  have hA : 0 < A := (add_pos_of_nonneg_of_pos hJ zero_lt_one).trans_le (le_max_right ..)
  have hJ' : J ≤ A := (lt_add_one _).le.trans (le_max_right ..)
  refine ⟨A,hA,?_⟩
  suffices aux : ∀ n r s : ℕ, s-r = n → R ≤ r → 0 < r → r ≤ s → Control β ν A r s by
    filter_upwards [eventually_ge_atTop R,eventually_gt_atTop 0] with r hr hp s hs
    exact aux _ r s rfl hr hp hs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r s hn hRr hr hrs
    have hc' := hc β (by exact ⟨hν.pos,hν.le⟩) r hr
    rcases le_total s (b*r) with hs|hs
    · intro X M hX hM h₆
      exact (Thermal.Detect.Displacement.Odd.initial hν hC hc' hr hX.base hM h₆ s).trans
        (Induction.near hν.free hg hr hrs hs hJ' hM.le)
    have h₁ : 2*r ≤ width d*r := Nat.mul_le_mul_right r (width_ge d)
    have h₂ : 8*(width d*r) ≤ s := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right r hb).trans hs
    have he : Earlier β ν A r s := fun t l hrt ht htl hlt =>
      ih (l-t) (hlt.trans_eq hn) t l rfl (hRr.trans hrt) ht htl
    have hlow := hR r hRr s ((Nat.mul_le_mul_right r hb').trans hs) A hA (le_max_left ..) he
    exact Induction.step hν hg hA hC hc' hr hd hw hb ht hs hlow
      (he _ _ le_rfl hr (by omega) (by omega))
      (he _ _ (by omega) (by omega) (by omega) (by omega))

theorem Resolves.mirror (hh : Resolves β ν) (hν : Thermal.Detect.Row β ν)
    (ha : Determinant.AxialPower β) : Direction.MirrorPower β ν true := by
  obtain ⟨A,hA,hc⟩ := hh.controlled hν ha
  refine ⟨A,hA,?_⟩
  filter_upwards [hc] with r hr X hs hx s hrs
  let M := Direction.moment (Thermal.Detect.freeCube β (2*r)) 6 X
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have h₆ : Thermal.Detect.Displacement.Odd.moment β r X = M^6 := by
    unfold M
    rw [show (6:ℝ≥0∞) = ((6:ℕ):ℝ≥0∞) by norm_num,Reverse.moment_pow _ _ (by decide)]
    rfl
  have hX : Test r X := ⟨hs.test hx, hs.spin⟩
  have ht : Tendsto (fun m => A * Direction.weight ν true r s * m) (𝓝[>] M)
      (𝓝 (A * Direction.weight ν true r s * M)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hlt : M < L := hL
  exact hr s (by omega) X L hX (hM.trans_lt hlt)
    (h₆.trans_le (pow_le_pow_left₀ hM hlt.le _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
