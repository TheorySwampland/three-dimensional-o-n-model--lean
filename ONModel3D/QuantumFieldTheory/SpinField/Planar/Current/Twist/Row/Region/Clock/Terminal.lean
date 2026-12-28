module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Ingress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Erase

/-! On the remaining ordinary graph the selected endpoints control
the whole field continuation. The terminal time is charged in the
original counting measure on the outer box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open StatisticalMechanics.PhaseDiagram NonGaussian
open Scaling.Thermal Scaling.Thermal.Length
open Weak (level ghost)
open Jump (tile mean)
open Label.Diagonal (Local terminalCost)
open Current.Field.Time

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Bridge.Graph I E} {q : I → ℝ} {P : Site → I} {y : I}
    {c d e K T f ξ Y : ℝ} {s t L : ℕ} {z : Site}

theorem erase_total (S : Finset I) {h : ℝ} (hh : 0 ≤ h) {r : Option I → ℝ}
    (hr : r none = 0) (D A : Finset Site) :
    Volume.total (ghost G S hh) D (some ∘ P) (some y) r A =
      Volume.total G D P y (r ∘ some) A := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Current.Field.Time.Erase.reading G S hh hr y (P i)
    (Label.continuous_clock r A (some ∘ P)).measurable

private theorem normalize {u v M U B X R Z H : ℝ} (hv : 0 < v) (hm : 0 < M)
    (hU : 0 < U) (hB : 0 ≤ B)
    (hb : B * v ≤ T * X * f)
    (he : X^2 * (u/v)^2 ≤ H * (R/M * Z / M / U)) :
    (B * (u*M))^2 ≤ H * (T*f)^2 / U * R * Z := by
  have h₀ := pow_le_pow_left₀ (mul_nonneg hB hv.le) hb 2
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₀
    (sq_nonneg (u/v*M))).trans ?_)
  · field_simp
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right he
    (sq_nonneg (T*f*M))).trans_eq ?_)
  · ring
  field_simp

theorem terminal (ht : 1 ≤ t) (hs : t ≤ s) (hL : 6 ≤ L)
    (hc : 0 < c) (he : 0 < e) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X betaChi t ≤ c/8 * X betaChi s)
    (hz : z ∈ box (2*s)) (hq : 0 ≤ q)
    (hm : Jump.Traits G P q betaChi c d (tile t z) s t y)
    (hl : Local G q (tile t z) P (tile (2*t) z) K (e * level betaChi t ^ 2)
      (Qualification.amplitude (XY.freeState betaChi) t))
    (hY : 0 ≤ Y) (hf : Y * level betaChi t^2 ≤ T * mean G q P (tile t z) y * f) :
    (Y * (level betaChi s^2 * (box (3*s)).card))^2 ≤
      terminalCost K (2/ξ) e (c/1372) * (T*f)^2 / Volume.unit t *
        (∑ v ∈ box (3*s), Bridge.response G q y (P v)) *
          Volume.total G (box (3*s)) P y q (tile t z) := by
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨Threshold.betaChi_pos,le_rfl⟩
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (ht.trans hs)
  have h₁ := Jump.scale hβ ht (by omega : 1 ≤ L+3)
  push_cast at h₁
  have h₂ : 2 * X betaChi ((L+3)*t) ≤ c/8 * X betaChi s := by linarith only [h₁,hn]
  have hb : ((Weak.Lower.bad G q P (tile t z) s (c * X betaChi s)).card:ℝ) ≤
      (tile t z).card / 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos h₀)
    have hd := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_le.mpr hs) 2)
      (Nat.cast_nonneg (α := ℝ) (tile t z).card)
    linarith only [hm.bound,hd]
  exact normalize (sq_pos_of_pos (Weak.level_pos hβ ht)) (by rw [Pressure.box_card]; positivity)
    (Volume.unit_pos ht) hY hf
    (hl.selected_time hq ht he hβ (ht.trans hs) hL hc hz hξ hu hb hm.upper h₂ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
