module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Signal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Putting the signed signal and an unmasked point in the same graph
costs the product of their two scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing unit_cost expense)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Direct)
open Source.Strong.Local (cover count price split physical)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C R H r : ℝ}
    {F : Frame} {f g : Point 2 → ℝ} {T : Finset Site} {P : Pricing F.ν B}

def volumeFee (R H : ℝ) := 1458*R^3*H

theorem Signal.scale (hR : 1 ≤ R) (hg : Signal R H g) (_hρ : 0 < F.ρ) :
    ∃ w : Point 2 → ℝ, CompactSource w ∧ (∀ x, ‖x‖ > R → w x = 0) ∧
      (∀ x, 1458 * R^3 * |w x| ≤ 1) ∧ (∀ x, g x = 0 → w x = 0) ∧
      F.field g = volumeFee R H • F.field w := by
  let M := volumeFee R H
  have hr := zero_lt_one.trans_le hR
  have hH := hg.nonneg
  have ha : 0 ≤ M := by unfold M volumeFee; positivity
  refine ⟨M⁻¹ • g,⟨hg.compact.integrable.smul _,hg.compact.compact.smul_left
    (f := fun _ => M⁻¹)⟩,fun x hx => by simp [hg.support x hx],?_,
    fun x hx => by simp [hx],?_⟩
  · intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr ha),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg.bound x)
      (by positivity : 0 ≤ 1458*R^3)) (inv_nonneg.mpr ha)).trans ?_
    change M⁻¹ * M ≤ 1
    rcases eq_or_lt_of_le ha with he|he
    · simp [← he]
    rw [inv_mul_cancel₀ he.ne']
  rw [← Source.Deformation.field_scale,smul_smul]
  rcases eq_or_lt_of_le hH with he|he
  · have hz : g = 0 := funext fun x => abs_nonpos_iff.mp ((hg.bound x).trans he.ge)
    rw [hz,smul_zero]
  have hm : 0 < M := by unfold M volumeFee; positivity
  rw [mul_inv_cancel₀ hm.ne',one_smul]

theorem Graph.direct (h : Graph F.ν B C) (hr : F.Ready P r)
    (hR : 1 ≤ R) (hg : Signal R H g) (hT : F.CoversField g T) :
    Direct F B T (F.field g) (volumeFee R H * (C+C)) := by
  have hp := hr.smooth
  have ho := Frame.covered_field hp hg.compact
  have hm : 0 ≤ volumeFee R H := by
    unfold volumeFee
    exact mul_nonneg (by have := zero_le_one.trans hR; positivity) hg.nonneg
  have hc := zero_le_one.trans h.cost
  refine ⟨by positivity,ho,hT.field_support hp hg.compact,?_⟩
  intro f hf D hd
  obtain ⟨w,hw,h₁,h₂,h₃,he⟩ := hg.scale hR hp
  have hi := h.signed hr.time ⟨hp,by linarith only [hr.radius,hr.room,hr.small]⟩
    hR hf hw h₁ h₂ (T := D) (fun x hx => hT.mono hd x (fun hi => hx (h₃ x hi)))
  have hy : (fun σ => |F.field g σ|) = volumeFee R H • (fun σ => |F.field w σ|) := by
    funext σ
    rw [he,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hm]
  rw [hy,Price.mean_smul]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hi.linear) hm

theorem Graph.sensor (h : Graph F.ν B C) (hr : F.Ready P r)
    (hR : 1 ≤ R) (hg : Signal R H g) (hT : F.CoversField g T) :
    Direct F B (F.region 0 r ∪ T) (F.point 0 * F.field g)
      ((F.ρ^3)⁻¹ * volumeFee R H * (P.L + (C+C))) := by
  have hp := hr.smooth
  have hl := P.sensor.positive
  have hh := h.direct hr hR hg hT
  have hs := Source.Expansion.sensor hr 0
  rw [Frame.position_zero] at hs
  have hm : 0 ≤ volumeFee R H := by
    unfold volumeFee
    exact mul_nonneg (by have := zero_le_one.trans hR; positivity) hg.nonneg
  have hc := zero_le_one.trans h.cost
  refine ⟨by positivity,hs.bounded.mul hh.bounded,fun _ _ e => congrArg₂ (· * ·)
    ((hs.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hh.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e),?_⟩
  intro f hf D hd
  obtain ⟨w,hw,h₁,h₂,h₃,he⟩ := hg.scale hR hp
  have hv : 2*F.ρ ≤ 1 := by linarith only [hr.radius,hr.room,hr.small,hp]
  have hu := P.sensor.window rfl hp hv hr.large hr.sensor_size hf (z := 0)
    (D := D) (fun x hx => hd (Finset.mem_union_left _ (hr.point_cover 0 x hx)))
  rw [Frame.position_zero] at hu
  have hi := h.signed hr.time ⟨hp,by linarith only [hv]⟩ hR hf hw h₁ h₂ (T := D)
    (fun x hx => hT.mono (Finset.subset_union_right.trans hd) x (fun hi => hx (h₃ x hi)))
  have ha : 0 ≤ (F.ρ^3)⁻¹ * volumeFee R H := by positivity
  refine (hu.mixed hi (hs.bounded.mul hh.bounded) ha ?_).trans ?_
  · intro σ
    refine le_trans ?_ (mul_le_mul
      (mul_le_mul_of_nonneg_left (Price.linear_le hu.range.1 _) ha)
      (Price.linear_le hi.range.1 _) (abs_nonneg _)
      (mul_nonneg ha (mul_nonneg hu.range.1.le (exp_pos _).le)))
    rw [he]
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hp 3),abs_of_nonneg hm]
    field_simp
    exact le_rfl
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hu.range.2) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
