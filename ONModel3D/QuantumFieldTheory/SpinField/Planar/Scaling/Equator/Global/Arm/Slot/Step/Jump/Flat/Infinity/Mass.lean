module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Cap.Convergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total pressure in the tilted comparison sector

Rotating the sector about its root changes the arclength parameter
by a cosine factor. This cancels the sine in the force identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

variable {S : Finset Sweep.Site → ℝ} {b R e p d L K : ℝ}

def tilted (S : Finset Sweep.Site → ℝ) (d p : ℝ) :=
  Lo S (π/2-d) (p * (cos d)⁻¹)

theorem acute_complement (hd : d ∈ Ioo 0 (π/2)) : π/2-d ∈ Ioo 0 (π/2) :=
  ⟨sub_pos.mpr hd.2,sub_lt_self _ hd.1⟩

private theorem cosine (hd : d ∈ Ioo 0 (π/2)) : 0 < cos d :=
  cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans hd.1,hd.2⟩

private theorem sector_iff (hd : d ∈ Ioo 0 (π/2)) (p : ℝ) (w : ℂ) :
    rotation (Circle.exp (-d)) w + ((p * (cos d)⁻¹ : ℝ) : ℂ) ∈ sharp (π/2-d) ↔
      w ∈ sector p d := by
  have hc := cosine hd
  have h₁ : cos d * (p * (cos d)⁻¹) = p := by
    rw [mul_left_comm,mul_inv_cancel₀ hc.ne',mul_one]
  have h₂ : cos d * (Scale.Pose.level d w).re - sin d * (Scale.Pose.level d w).im = w.re := by
    rw [Scale.Pose.level_re,Scale.Pose.level_im]
    linarith only [congrArg (w.re * ·) (sin_sq_add_cos_sq d)]
  rw [← Scale.Pose.level]
  simp only [sharp,sector,mem_ofPred_eq,Complex.add_im,Complex.ofReal_im,add_zero,
    Complex.add_re,Complex.ofReal_re,sin_pi_div_two_sub,cos_pi_div_two_sub,mul_add,h₁,
    gt_iff_lt,tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hc]
  exact and_congr (by rw [Scale.Pose.level_im,sub_neg]) (by constructor <;> intro h <;>
    linarith only [h,h₂])

theorem sector_eq (S : Finset Sweep.Site → ℝ) (hd : d ∈ Ioo 0 (π/2)) (p : ℝ) :
    inside S (sector p d) 0 = tilted S d p := by
  have h := inside_motion S _ _ (sector_iff hd p) 0
  rw [map_zero,zero_add] at h
  exact h.symm

theorem measurable_tilted (S : Finset Sweep.Site → ℝ) (d : ℝ) : Measurable (tilted S d) :=
  (measurable_Lo S _).comp (measurable_id'.mul_const _)

theorem tilted_abs (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hd : d ∈ Ioo 0 (π/2)) (hp : 0 < p) : |tilted S d p| ≤ Erase.B S p := by
  have hc := cosine hd
  apply Lo_half hs.submod hs.site he (Ioo_subset_Ioc_self (acute_complement hd))
  rw [← div_eq_mul_inv,le_div_iff₀ hc]
  exact mul_le_of_le_one_right hp.le (cos_le_one d)

theorem integrable_tilted (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hd : d ∈ Ioo 0 (π/2)) :
    IntegrableOn (tilted S d) (Ioi 0) := by
  refine (Erase.integrable_B hs he hK hh).mono' (measurable_tilted S d).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [Real.norm_eq_abs]
  exact tilted_abs hs he hd hp

theorem tilted_mass (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hd : d ∈ Ioo 0 (π/2)) :
    (∫ p in Ioi 0, tilted S d p) = stripCeiling S / 2 * (1 - sin d) := by
  unfold tilted
  rw [integral_comp_mul_right_Ioi (Lo S (π/2-d)) 0 (inv_pos.mpr (cosine hd)),
    zero_mul,inv_inv,Scale.Near.mass hs hf he hK hh (acute_complement hd),smul_eq_mul,
    sin_pi_div_two_sub,cos_pi_div_two_sub,mul_div_cancel₀ _ (cosine hd).ne']

def angle (n : ℕ) := Scale.Cap.tilt (π/2) n

theorem angle_mem (n : ℕ) : angle n ∈ Ioo 0 (π/2) := by
  have h := Scale.Cap.tilt_mem pi_div_two_pos n
  exact ⟨h.1,h.2.trans_lt (by linarith only [pi_pos])⟩

theorem angle_limit : Tendsto angle atTop (𝓝 0) :=
  Scale.Cap.tilt_zero (π/2)

theorem mass_limit (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K) :
    Tendsto (fun n => ∫ p in Ioi 0, tilted S (angle n) p) atTop (𝓝 (stripCeiling S / 2)) := by
  simp_rw [tilted_mass hs he hf hK hh (angle_mem _)]
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((continuous_sin.tendsto 0).comp angle_limit)
  simpa only [Function.comp_def,sin_zero,sub_zero,mul_one] using h.const_mul (stripCeiling S / 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
