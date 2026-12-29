module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Small.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The hinge cost is split at the geometric mean of the angular
and radial scales. The projected force controls the part at the hinge.
Straight half disks control the remaining annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner Incidence

variable {S : Finset Sweep.Site → ℝ} {M K H T A b l N : ℝ}

theorem ray_integrable (hs : SiteBound S M) (b A N t u v : ℝ) :
    IntegrableOn (Pose.H S b A N t) (Ioo u v) := by
  have hp : Measurable (fun l : ℝ => (N,l)) := measurable_const.prodMk measurable_id'
  have hu := (Cap.measurable_H S b A t).comp hp
  change Measurable (fun l : ℝ => Pose.H S b A N t l) at hu
  exact Integrable.of_bound hu.aestronglyMeasurable M (.of_forall fun l => by
    rw [Real.norm_eq_abs]; exact inside_bound hs (Pose.body b N t A) (Path.ray t l))

theorem weight {f : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (hi : IntegrableOn f (Ioo u v)) :
    IntegrableOn (fun l => l * f l) (Ioo u v) := by
  refine Integrable.bdd_mul (c := v) hi measurable_id'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  rw [Real.norm_eq_abs,abs_of_nonneg (hu.trans hl.1.le)]
  exact hl.2.le

private theorem coefficient {D C : ℝ} (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2))
    (hd : 0 ≤ D) (hc : sin b * D ≤ C) :
    A * √b * D ≤ 2*A / √b * C := by
  have hu : (1:ℝ)/2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have hv := (mul_le_mul_of_nonneg_right hu hb.1.le).trans (mul_le_sin hb.1.le hb.2.le)
  have hw : b*D ≤ 2*C := by linarith only [mul_le_mul_of_nonneg_right hv hd,hc]
  rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.mpr hb.1)]
  calc
    _ = A * (b*D) := by
      calc
        _ = A * ((√b)^2 * D) := by ring
        _ = _ := by rw [sq_sqrt hb.1.le]
    _ ≤ A * (2*C) := mul_le_mul_of_nonneg_left hw ha.le
    _ = _ := by ring

private theorem hinge {f : ℝ → ℝ} {C : ℝ} (ha : 0 < A) (hb : b ∈ Ioo 0 (π/2))
    (hi : IntegrableOn f (Ioo 0 N)) (hf : ∀ x, 0 ≤ f x) (hn : A * √b ≤ N)
    (hp : sin b * (∫ l in Ioo 0 N, f l) ≤ C) :
    (∫ l in Ioo 0 (A*√b), l * f l) ≤ 2*A / √b * C := by
  have had := mul_pos ha (sqrt_pos.mpr hb.1)
  have hh := hi.mono_set (Ioo_subset_Ioo_right hn)
  refine (setIntegral_mono_on (weight le_rfl hh) (hh.const_mul (A*√b)) measurableSet_Ioo
    (fun x hx => mul_le_mul_of_nonneg_right hx.2.le (hf x))).trans ?_
  rw [integral_const_mul]
  have hj := setIntegral_mono_set hi (.of_forall hf)
    (s := Ioo 0 (A*√b)) (.of_forall fun _ hx => ⟨hx.1,hx.2.trans_le hn⟩)
  exact (mul_le_mul_of_nonneg_left hj had.le).trans
    (coefficient ha hb (integral_nonneg hf) hp)

theorem bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 10*A ≤ H) (hb : b ∈ Ioc (0:ℝ) (1/100)) :
    (∫ l in Ioo 0 (2*A), l * (Pose.H S b A (H/sin b) b l - Pose.H S b (2*A) (H/sin b) b l)) ≤
    2*A / √b * (stripGap S A + Force.F S A H (A/4)) +
      2 * ∫ l in Ioo (A*√b) (2*A), l * Erase.B S (l/2) := by
  let f (l : ℝ) := Pose.H S b A (H/sin b) b l - Pose.H S b (2*A) (H/sin b) b l
  have hi (u v : ℝ) : IntegrableOn f (Ioo u v) :=
    (ray_integrable hs.site _ _ _ _ _ _).sub (ray_integrable hs.site _ _ _ _ _ _)
  have hu := acute hb
  have hpos := mul_pos ha (sqrt_pos.mpr hb.1)
  have hle : A * √b ≤ 2*A := by
    have hj := sqrt_le_one.mpr (show b ≤ 1 by linarith only [hb.2])
    linarith only [ha,mul_le_mul_of_nonneg_left hj ha.le]
  have hn : 4*A ≤ H/sin b := by
    rw [le_div_iff₀ (acute_sine hu)]
    linarith only [mul_le_mul_of_nonneg_left (sin_le_one b) ha.le,ha,hH]
  have hh' : 0 < H := by linarith only [hH,ha]
  have h₁ := hinge ha hu (hi 0 (H/sin b)) (limit_nonneg hs ha hu H)
    (hle.trans (by linarith only [hn,ha])) (limit_flux hs hf he hK hh ha hh' hu)
  rw [← Erase.split hpos.le hle (weight le_rfl (hi 0 (2*A)))]
  refine add_le_add h₁ ?_
  rw [← integral_const_mul]
  have hc := (Shift.cap_integrable hs he hK hh).mono_set
    (show Ioo (A*√b) (2*A) ⊆ Ioi 0 from fun x hx => hpos.trans hx.1)
  refine setIntegral_mono_on (weight hpos.le (hi _ _))
    ((weight hpos.le hc).const_mul 2) measurableSet_Ioo ?_
  intro l hl
  have hl' : l ∈ Ioo 0 (H/sin b) :=
    ⟨hpos.trans hl.1,by linarith only [hl.2,hn,ha]⟩
  have h₂ := limit_disk hs he ha hu hl'
  have h₃ := limit_disk hs he (mul_pos two_pos ha) hu hl'
  rw [min_eq_left (by linarith only [hl.2,hn] : l ≤ H/sin b-l)] at h₂ h₃
  have hh₁ := sub_le_sub (abs_le.mp h₂).2 (abs_le.mp h₃).1
  change l * f l ≤ 2 * (l * Erase.B S (l/2))
  unfold f
  linarith only [mul_le_mul_of_nonneg_left hh₁ hl'.1.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Near
end
