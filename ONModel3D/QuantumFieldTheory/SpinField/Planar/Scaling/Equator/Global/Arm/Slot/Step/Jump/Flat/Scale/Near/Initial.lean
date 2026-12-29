module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Tip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At finite strip heights the horizontal projection of the upper
ray bounds the full force. The two half-disk tails give a common
integrable majorant, leaving a factor of the sine at the initial angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

private theorem half (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    {f : ℝ → ℝ} (hi : IntegrableOn f (Ioo 0 (N/2)))
    (hu : ∀ l ∈ Ioo 0 (N/2), f l ≤ Erase.B S (l/2)) :
    (∫ l in Ioo 0 (N/2), f l) ≤ 2 * Erase.tail S 0 := by
  have hk := Shift.cap_integrable hs he hK hh
  have hc := Shift.cap_mass S 0
  rw [zero_div] at hc
  rw [← hc]
  refine (setIntegral_mono_on hi (hk.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hu).trans ?_
  exact setIntegral_mono_set hk (.of_forall fun _ => Erase.B_nonneg hs he _)
    (Eventually.of_forall fun _ h => h.1)

theorem total (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hn : 0 < N) (hb : b ∈ Ioo 0 (π/2)) (hT : N ≤ T) :
    (∫ l in Ioo 0 N, read S T (N*sin b) A b l) ≤ 4 * Erase.tail S 0 := by
  let f := read S T (N*sin b) A b
  have hi := integrable_read hs.site T (N*sin b) A b
  have hd (v : ℝ) (hv : v ∈ Ioo 0 N) : f v ≤ Erase.B S (min v (N-v)/2) :=
    (le_abs_self _).trans (disk hs he ha hb hv hT)
  have hp := (half_pos hn).le
  have hq := (half_lt_self hn).le
  have h₁ : (∫ l in Ioo 0 (N/2), f l) ≤ 2 * Erase.tail S 0 := by
    refine half hs he hK hh (hi _ _) fun l hl => ?_
    have h := hd l ⟨hl.1,hl.2.trans_le hq⟩
    rwa [min_eq_left (by linarith only [hl.2] : l ≤ N-l)] at h
  have hr : N - N/2 = N/2 := by ring
  have heq := intervalIntegral.integral_comp_sub_left (a := 0) (b := N/2) f N
  rw [sub_zero,hr,intervalIntegral.integral_of_le hp,intervalIntegral.integral_of_le hq,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc] at heq
  have hi' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hq).mpr (hi _ _)).comp_sub_left N
  rw [hr,sub_self] at hi'
  have h₂ : (∫ l in Ioo (N/2) N, f l) ≤ 2 * Erase.tail S 0 := by
    rw [← heq]
    refine half hs he hK hh ((intervalIntegrable_iff_integrableOn_Ioo_of_le hp).mp hi'.symm)
      fun l hl => ?_
    have h := hd (N-l) ⟨sub_pos.mpr (hl.2.trans_le hq),sub_lt_self _ hl.1⟩
    rwa [sub_sub_cancel,min_eq_right (by linarith only [hl.2] : l ≤ N-l)] at h
  rw [← Erase.split hp hq (hi 0 N)]
  change (∫ l in Ioo 0 (N/2), f l) + (∫ l in Ioo (N/2) N, f l) ≤ _
  linarith only [h₁,h₂]

theorem first (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hb : b ∈ Ioc (0:ℝ) (1/100)) (hT : H / sin b ≤ T) :
    F S T H 0 A (Path.straight b) ≤ 4 * sin b * Erase.tail S 0 := by
  have hp := acute_sine (acute hb)
  have hn := div_pos hH hp
  have ht := hn.trans_le hT
  have hu := total hs he hK hh ha hn (acute hb) hT
  rw [div_mul_cancel₀ _ hp.ne'] at hu
  have hv := hs.monotone (mem_Ioi.mpr ht) (mem_Ioi.mpr (add_pos ht hH)) (le_add_of_nonneg_right hH.le)
  rw [projection hs ht hH (acute hb)]
  linarith only [hv,mul_le_mul_of_nonneg_left hu hp.le]

theorem initial (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hb : b ∈ Ioc (0:ℝ) (1/100)) (hT : H / sin b ≤ T) :
    W S T H 0 A (2*A) (Path.straight b) ≤ A * (4 * sin b * Erase.tail S 0) := by
  let c := 4 * sin b * Erase.tail S 0
  have hi : IntegrableOn (fun _ => c) (Ioo A (2*A)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have heq : (∫ _ in Ioo A (2*A), c) = A*c := by
    rw [setIntegral_const,Real.volume_real_Ioo,show 2*A-A = A by ring,
      max_eq_left ha.le,smul_eq_mul]
  refine le_trans ?_ heq.le
  unfold W
  refine integral_mono_of_nonneg (.of_forall fun _ => F_nonneg hs (profile H b).1 _ _ _ _) hi ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with a h
  exact first hs he hK hh (ha.trans h.1) hH hb hT

theorem initial_small (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (ha : 0 < A) (hH : 0 < H)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop,
      W S T H 0 A (2*A) (Path.straight b) < ε := by
  have hl : Tendsto (fun b : ℝ => A * (4 * sin b * Erase.tail S 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sin_zero,mul_zero,zero_mul] using
      (((continuous_sin.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul 4).mul_const
        (Erase.tail S 0)).const_mul A
  filter_upwards [hl.eventually (eventually_lt_nhds hε),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds] with b ht h₁ h₂
  filter_upwards [eventually_ge_atTop (H / sin b)] with T hT
  exact (initial hs he hK hh ha hH ⟨h₁,h₂.le⟩ hT).trans_lt ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
