module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay.Separation

/-! For each requested label strength one can choose a delay before
the true record is chosen. The price threshold is common to all these
delays, even if the requested strengths are unbounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)

variable {l L B : ℕ} {δ a ξ c : ℝ}

theorem gaps_of_delays (hδ : 0 < δ) (ha : 12*a ≤ δ)
    (hl : 4 ≤ l) (hL : 6 ≤ L) (hl' : l < L) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B)
    (hc : 0 < c)
    (he : ∀ t : ℕ, 1 ≤ t → 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤
      c/2 * level betaChi t^2)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (H : ℕ → ℝ) (hH : ∀ k, 0 < H k) :
    ∃ d : ℕ → ℕ, ∀ᶠ s : ℕ in atTop, Record l s δ → ∀ k j : ℕ,
      j+d k ≤ Nat.log 2 s → ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) →
      Remote.Inner betaChi c (2^j) →
      ∃ᶠ P : Side in atTop, ¬ Labels P ξ (H k) s (2^j) l L B := by
  obtain ⟨M, hw, hb, hsep⟩ := Delay.separation hl hB L
  choose d _hpos hd using fun k => Delay.cutoff M (2 * discount (portion B) (Remote.factor c) ξ (H k) L)
  have hp := allowance_pos (portion_pos (show 1 ≤ B by omega))
  refine ⟨d,?_⟩
  filter_upwards [Delay.budget (by omega : 1 ≤ l) hδ ha
    (by positivity : 0 ≤ 2 / allowance (portion B))] with s hs hr k j hj hgap hi
  have ht : 1 ≤ 2^j := one_le_pow₀ one_le_two
  obtain ⟨hm,hfar⟩ := hd k s j hr.pos hj
  exact hr.blocks hδ.le ht hL hl hl' ((Nat.mul_le_mul_right _ hw).trans hm)
    hB hC ((Nat.mul_le_mul_right _ hb).trans hm) hi hc (he _ ht) (hH k) hξ hu
    (hsep s _ (hr.weaken hδ.le) ht hm) (hs hr j (by omega) hgap) hfar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
