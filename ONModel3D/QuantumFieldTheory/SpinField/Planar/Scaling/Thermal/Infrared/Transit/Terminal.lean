module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Terminal.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Terminal.Removal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Terminal

/-! The terminal window has one excess plus sign. The packet recursion runs
at a single mesh and takes the thermal limit only after its last cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Filter NonGaussian QFTInfra.Foundation Collision
open Collision.Odd hiding ReadyAt
open Collision.Replica hiding price pack
open Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Stress.Fusion.Odd (Good Removal Close cost cost_pos cost_step cost_mono weight weight_nonneg
  mixed_le transfer split_perm)
open Length.Return (Path Active)

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {δ u ε L H C M T η t E : ℝ}
    {S : Stack} {d n : ℕ} {P N : List Site}

private theorem on_row {ν : State} (hν : Active ν) (hL : 0 < L)
    (ht : 0 < t) (he : 0 ≤ E)
    (hr : Removal n d P N δ u t E (foldedAt S ν z n Γ L P N))
    (hs : ∀ i, Inside n δ i → |singleAt S ν z n Γ L P N i| ≤ E) (k : ℕ) :
    Good n d P N δ u t E (foldedAt S ν z n Γ L P N) k := by
  induction k with
  | zero =>
    intro A B ha hc hp hn hk
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp hc
    simpa only [cost,List.length_nil,pow_zero,one_mul,mul_one] using! hs p (ha.plus p (by simp))
  | succ k ih =>
    intro A B ha hc hp hn hk
    rcases hk.eq_or_lt with hk | hk
    · have hw := weight_nonneg (k+1)
      have hw' := cost_pos k
      have hb := mixed_le hr ht he ih
        (fun U V => folded_perm_at S ν z n Γ L P N (split_perm U) (split_perm V))
        (transfer S ν z n Γ L P N) ha hp hn hc hk
      refine (Terminal.pure_le S hν z n Γ hL P N A B hc (by omega) (by positivity) hb).trans ?_
      rw [hk,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_step k) he)
        (pow_pos ht _).le
    exact (ih A B ha hc hp hn (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (cost_mono (Nat.le_succ k)) he) (pow_pos ht _).le)

theorem terminal (h : Length.Return.Odd.ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hL : H ≤ L)
    (hu : 0 < u) (hδ : δ ≤ ε) :
    ∀ᶠ n in Γ.net, ∀ {P N A B}, Target n H L d P N → Close n δ u A B →
      A.length = B.length + 1 → A.length + P.length ≤ d → B.length + N.length ≤ d →
      ∀ R : ℝ, 0 ≤ R → (∀ i, Inside n δ i → |singleAt S (ν n) z n Γ L P N i| ≤ R) →
      |foldedAt S (ν n) z n Γ L P N (pack A) (pack B) / Γ.rate u ^ B.length / cost B.length| ≤
        R + price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [removal h d hL hu hδ] with n hh P N A B ht ha hc hp hn R hR hs
  have ht' := Γ.pos hu
  let D := price d T * (Γ.rate ε / Γ.rate u)
  have hD : 0 ≤ D := mul_nonneg (zero_le_one.trans (price_one d h.nonneg))
    (div_pos (Γ.pos h.centered.pos) ht').le
  have hr : Removal n d P N δ u (Γ.rate u) (R + D) (foldedAt S (ν n) z n Γ L P N) := by
    intro a b x y h₁ h₂ h₃ h₄ h₅ h₆
    refine (hh ht a b x y h₁ h₂ h₃ h₄ h₅ h₆).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR) (pow_pos ht' _).le)
      le_rfl) (pow_pos ht' _).le
  have hb := on_row (h.control.free n) (h.pos.trans_le hL) ht' (add_nonneg hR hD) hr
    (fun i hi => (hs i hi).trans (le_add_of_nonneg_right hD)) B.length A B ha hc hp hn le_rfl
  rw [abs_div,abs_div,abs_of_pos (cost_pos _),abs_of_pos (pow_pos ht' _),
    div_le_iff₀ (cost_pos _),div_le_iff₀ (pow_pos ht' _)]
  exact hb.trans_eq (by unfold D; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
