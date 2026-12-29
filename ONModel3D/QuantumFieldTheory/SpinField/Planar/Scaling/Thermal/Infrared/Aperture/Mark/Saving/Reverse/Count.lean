module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Local.Definition

/-! Count marks before averaging their exterior partners. Each
chosen site costs at most one clock unit in addition to the charge
amplitude squared. The bound is uniform in the first exit radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse

open NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Reverse
open scoped ENNReal

variable {β : Length.Band}
local notation "ν" => XY.freeState β
local notation "G" N => Clock.graph β N

variable {N j r : ℕ} {x y u v : Cell N} {L t S C : ℝ}

theorem band_card (x : Site) (t : ℝ) (hS : S ≤ (2:ℝ)^j) :
    ((band (N := N) x t S).card : ℝ) ≤ 27 * ((2:ℝ)^j)^3 := by
  have hm : (band (N := N) x t S).card ≤ (Contact.around x (2^j)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_) Subtype.val_injective.injOn
    rw [Finset.mem_coe,Contact.around_mem,← dist_eq_norm,Nat.cast_pow,Nat.cast_two]
    exact (Finset.mem_filter.mp ha).2.2.le.trans hS
  rw [Contact.around_card] at hm
  refine (Nat.cast_le.mpr hm).trans ?_
  simpa [show ((2:ℝ)+1)^3 = 27 by norm_num] using Contact.cube_upper 1 (t := 2^j) (one_le_pow₀ one_le_two)

private theorem count {I : Type} {A : Finset I} {B R : ℝ} {f : I → ℝ≥0∞}
    (hB : (A.card:ℝ) ≤ B) (hR : 0 ≤ R) (hf : ∀ a ∈ A, f a ≤ ENNReal.ofReal R) :
    (∑ a ∈ A, f a) ≤ ENNReal.ofReal (B*R) := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB hR)

theorem count_single (hc : Local.Charges β x y L t S r j C)
    (hC : 0 < C) (hS : S ≤ (2:ℝ)^j) (hu : 2*S ≤ dist u.val x.val) (hv : 2*S ≤ dist v.val x.val) :
    (∑ a ∈ band x.val t S, forward (G N) (ball x.val L) x y (a,a) (u,v)) ≤
      ENNReal.ofReal (27*C * Contact.clock ν j * amplitude ν (2^j)^2) *
        ENNReal.ofReal (axial ν r + twoPoint ν (u.val-v.val)) := by
  have ha := (Length.Return.Active.band β).amplitude_pos (2^j)
  have hg := (Length.Return.Active.band β).axial_pos r
  have hi := (Length.Return.Active.band β).twoPoint_nonneg (u.val-v.val)
  have ht := Clock.clock_pos β j
  refine (count (band_card x.val t hS) (by positivity) (fun a he => hc.single a he u v hu hv)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),Contact.clock]
  congr 1
  ring

theorem count_paired (hc : Local.Charges β x y L t S r j C)
    (hC : 0 < C) (hS : S ≤ (2:ℝ)^j) :
    (∑ a ∈ band x.val t S, ∑ b ∈ partners x.val t S a,
      forward (G N) (ball x.val L) x y (a,a) (b,b)) ≤
        ENNReal.ofReal (27^2*C * Contact.clock ν j^2 * amplitude ν (2^j)^2) := by
  have ha := (Length.Return.Active.band β).amplitude_pos (2^j)
  have hb (a : Cell N) :
      ((partners x.val t S a).card:ℝ) ≤ 27 * ((2:ℝ)^j)^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))).trans (band_card x.val t hS)
  refine (count (band_card x.val t hS) (R := 27 * ((2:ℝ)^j)^3 * (C * amplitude ν (2^j)^4))
    (by positivity) (fun a he => count (hb a) (by positivity) (fun b he' =>
      hc.paired a he b (Finset.mem_filter.mp he').1 (Finset.mem_filter.mp he').2))).trans_eq ?_
  rw [Contact.clock]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
end
