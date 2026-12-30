module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Stretch.Single
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark
import Mathlib.Tactic.Ring

/-! The thermal exterior norm is controlled by its four-corner price for all aperture weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Filter Matrix
open Equator.Loop.Time.Light.Slab.Chess (period)
open Planar.Recovery.Plane.Defect.Mark (Axis span positive axis_of_even)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface outerLabels)
open Planar.Recovery.Plane.Balance.Optimize (twice price)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open Strip.Board.Space (flat flat_data)
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

theorem pressure (j k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let m := 2 * 2 ^ j
    let N := period m k
    ∀ᶠ n in atTop,
      Real.exp (((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure β - δ) * (m : ℝ) ^ 2) ≤
        ‖flat β n N N‖ := by
  let m : ℕ := 2 * 2 ^ j
  let N := period m k
  change ∀ᶠ n in atTop,
    Real.exp (((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure β - δ) * (m : ℝ) ^ 2) ≤
      ‖flat β n N N‖
  have hm : 0 < m := by dsimp [m]; positivity
  have harea : Flat.area β N N - δ * (m : ℝ) ^ 2 =
      ((((k + 1 : ℕ) : ℝ) ^ 2) * Flat.pressure β - δ) * (m : ℝ) ^ 2 := by
    simp only [Flat.area, show N.val = m * (k + 1) from rfl, Nat.cast_mul]
    ring
  filter_upwards [Flat.log_norm_lower β N N (show 0 < δ * (m : ℝ) ^ 2 by positivity)]
    with n hn
  rw [(flat_data β n N N).2.1, ← Real.exp_log (Flat.layer_norm_pos β n N N),
    Real.exp_le_exp, ← harea]
  exact hn

variable {d a u c A C : ℕ+} {k : ℕ}

theorem small_trace (d a u c : ℕ+) (L l n : ℕ) (h : Matrix (Active d L n) (Active d L n) ℝ) :
    (small β d a u c L l n h).trace = price (Strip.Stretch.outer β d a u c L (2*l+1) n) h :=
  Strip.Stretch.panel_trace β (surface (alternate d a) (alternate u c) fourᶜ) L l n
    (outerLabels d a u c L n) (twice (twice (twice h)))

set_option maxHeartbeats 1200000 in
theorem bound (D : Axis k d a) (U : Axis k u c) (j L l n : ℕ)
    (hx : d.val+A.val = 2*2^j*(k+1)) (hy : u.val+C.val = 2*2^j*(k+1))
    (h : Matrix (Active d L n) (Active d L n) ℝ) {p : ℝ}
    (hp : let m := 2*2^j; let N := period m k; Real.exp (p*(m:ℝ)^2) ≤ ‖flat β n N N‖) :
    (‖large β d A u C L l n h‖ / ‖Flat.layer β n (d+A) (u+C)‖^(2*(span L l).val))^4 ≤
      price (Strip.Stretch.outer β d a u c L (2*l+1) n) h / Real.exp (8*((span L l).val:ℝ)*p) := by
  have hB : (large β d A u C L l n h).PosSemidef := positive _
  have hC : (small β d a u c L l n h).PosSemidef := positive _
  have he := Defect.Chess.normalized_bound β hB hC (marks β D U j L l n hx hy h) hp
  let N := period (2*2^j) k
  have hn : ‖flat β n N N‖ = ‖Flat.layer β n (d+A) (u+C)‖ := by
    rw [show d+A = N from Subtype.ext hx,show u+C = N from Subtype.ext hy]
    exact (flat_data β n N N).2.1
  rw [← hn,← small_trace]
  exact he

theorem eventual (j L l : ℕ) (hd : k+1 = d.val+a.val) (hu : k+1 = u.val+c.val)
    (ha : Even a.val) (hc : Even c.val)
    (hx : d.val+A.val = 2*2^j*(k+1)) (hy : u.val+C.val = 2*2^j*(k+1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h : Matrix (Active d L n) (Active d L n) ℝ,
      (‖large β d A u C L l n h‖ / ‖Flat.layer β n (d+A) (u+C)‖^(2*(span L l).val))^4 ≤
      price (Strip.Stretch.outer β d a u c L (2*l+1) n) h /
        Real.exp (8*((span L l).val:ℝ)*(((k+1:ℕ):ℝ)^2*Flat.pressure β-δ)) := by
  obtain ⟨D⟩ := axis_of_even ha hd
  obtain ⟨U⟩ := axis_of_even hc hu
  filter_upwards [pressure β j k hδ] with n hp h
  exact bound β D U j L l n hx hy h hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
