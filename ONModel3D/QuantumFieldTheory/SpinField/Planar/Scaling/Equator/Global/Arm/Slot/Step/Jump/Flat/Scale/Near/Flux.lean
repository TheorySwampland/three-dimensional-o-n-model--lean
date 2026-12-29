module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Right
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use arc length on the upper front. Its projected change is
the difference of the two lower costs at the same strip heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

theorem projection (hs : StripEntropy S M) (hT : 0 < T) (hH : 0 < H)
    (hb : b ∈ Ioo 0 (π/2)) (A : ℝ) :
    F S T H 0 A (Path.straight b) = stripRate S T - stripRate S (T+H) +
      sin b * ∫ l in Ioo 0 (H / sin b), read S T H A b l := by
  have hp := acute_sine hb
  have hf := profile H b
  let f := pPos S T H 0 A (Path.straight b)
  have he : read S T H A b = fun l => f (l*sin b) := by
    ext l
    have hl : Path.straight b (l*sin b) = l*cos b := by
      rw [Path.straight,cot_eq_cos_div_sin,mul_assoc,mul_div_cancel₀ _ hp.ne']
    unfold f read pPos
    rw [hl]
    rfl
  have hi := intervalIntegral.integral_comp_mul_right (a := 0) (b := H / sin b) f hp.ne'
  rw [zero_mul,div_mul_cancel₀ _ hp.ne',smul_eq_mul,
    intervalIntegral.integral_of_le (div_pos hH hp).le,intervalIntegral.integral_of_le hH.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc] at hi
  rw [F_eq hs hT hH hf,he,hi,mul_inv_cancel_left₀ hp.ne']

theorem read_mono (hs : StripEntropy S M) {B : ℝ} (ha : A ≤ B) (T H b l : ℝ) :
    read S T H B b l ≤ read S T H A b l :=
  inside_antitone hs.submod hs.site (measurable_J _ _ _ _ (profile H b).1)
    (measurable_J _ _ _ _ (profile H b).1)
    (Set.union_subset_union (lower_subset T le_rfl ha) (Set.Subset.refl _)) _

theorem flux (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hT : A ≤ T) (hH : 0 < H) (hb : b ∈ Ioo 0 (π/2)) (B : ℝ) :
    sin b * (∫ l in Ioo 0 (H / sin b), read S T H A b l - read S T H B b l) ≤
      stripGap S A + Force.F S A H (A/4) := by
  have ht := ha.trans_le hT
  have h₁ := F_le_force hs (Erase.ceiling hs he hf hK hh ht) ha hT hH (profile H b)
    (by norm_num : (0:ℝ) ≤ 1/4) (fun y hy => by
      rw [Path.straight,cot_eq_cos_div_sin]
      exact (mul_pos hy.1 (div_pos (acute_cosine hb) (acute_sine hb))).le)
  have h₂ := F_nonneg hs (profile H b).1 T H 0 B
  rw [projection hs ht hH hb] at h₁ h₂
  rw [integral_sub (integrable_read hs.site _ _ _ _ _ _) (integrable_read hs.site _ _ _ _ _ _)]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
