module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Draw

/-! Combine the first approaches using the very same weights for
the successful field continuation, the remaining ordinary mass,
and the loss of the ordinary bridges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (ghost level target erase erase_nonneg)
open Scaling.Thermal.Length.Weak.Choose
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) {h : ℝ} (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ)
    {β c d ξ H K f ε : ℝ} {s t L n : ℕ} {D : (Option I → ℝ) → ℝ}

def outlay (s t n L : ℕ) (D : (Option I → ℝ) → ℝ) (ε : ℝ) :=
  collect G S hh p a q s t n L (debit (ghost G S hh) q none D ε (some ∘ P) s t)

def Tested (β c d ξ H K f : ℝ) (s t L : ℕ) (D : (Option I → ℝ) → ℝ) (ε : ℝ) : Prop :=
  ∀ z ∈ box (2*s), ∀ y r,
    At (ghost G S hh) (erase*q) none (target p z (L*t)) (some y) r →
    D (Function.update r none (q none)) ≤ ε →
      Reading G S hh P p q β c d ξ H K f s t L z y r

omit [Fintype I] [DecidableEq I] in
theorem outside (ha : p a ∉ box (3*s)) (hl : L*t ≤ s) (z : Site) (hz : z ∈ box (2*s)) :
    ¬ target p z (L*t) (some a) := by
  intro h
  have h₀ : ‖p a-z‖ ≤ (s:ℝ) := (mem_box_norm.mp h).trans (Nat.cast_le.mpr hl)
  have h₁ := (norm_le_norm_sub_add (p a) z).trans (add_le_add h₀ (mem_box_norm.mp hz))
  apply ha
  rw [mem_box_norm]
  push_cast at h₁ ⊢
  linarith only [h₁]

theorem collected (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hL : 6 ≤ L) (hl : L*t ≤ s)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 < H)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hv' : q none ≤ 1) (hp : 0 < f)
    (hf : f ≤ level β t * Real.sqrt (q none)) (ha : p a ∉ box (3*s))
    (hD : Measurable D) (h : Tested G S hh P p q β c d ξ H K f s t L D ε)
    (hr : usage G S hh p a q s t n L (box (3*s)) P ≠ ⊤)
    (hZ : outlay G S hh P p a q s t n L D ε ≠ ⊤) :
    income G S hh p a q s t n L D ε ≠ ⊤ ∧
    ((income G S hh p a q s t n L D ε).toReal * units β s t)^2 ≤
      multiplier c d ξ H * (K*f)^2 * (usage G S hh p a q s t n L (box (3*s)) P).toReal *
      (outlay G S hh P p a q s t n L D ε).toReal := by
  unfold usage collect at hr
  unfold outlay collect at hZ
  refine draw_balance (mul_nonneg erase_nonneg hq) (outside p a ha hl)
    (units_pos hβ (by omega) ht) (mul_nonneg (multiplier_pos hc hd hξ hH).le (sq_nonneg _))
    (suffix_measurable _ _ _ _ _ _ hD)
    (row_measurable _ _ _) (debit_measurable _ _ _ hD _ _ _ _) hr hZ ?_
  rintro z hz (_|y) r he
  · exact False.elim he.entered.inside
  exact reading_bound G S hh P p q hβ ht hs hL hc hd hH.le hz hξ hu hn hv hv' hp hf he
    (h z hz y r he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
