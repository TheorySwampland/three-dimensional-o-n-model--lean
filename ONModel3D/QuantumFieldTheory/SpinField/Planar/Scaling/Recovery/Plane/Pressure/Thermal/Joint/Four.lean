module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Overlap
import Mathlib.Tactic.Linarith

/-! The sum of the two doubled areas is exactly twice the area of
the uncut board. Only the edge cost remains in the fidelity bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Thermal.Pillow (alternate four gluing)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

open Filter StatisticalMechanics

private theorem ratio {x y z a b p q w e : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : a + b = 2 * p)
    (hi : |Real.log x - a*q| ≤ w + e/2)
    (ho : |Real.log y - b*q| ≤ w + e/2)
    (hf : |Real.log z - p*q| ≤ e/2) :
    Real.exp (-w-e) ≤ z / Real.sqrt (x*y) := by
  have hxy := mul_pos hx hy
  rw [← Real.le_log_iff_exp_le (div_pos hz (Real.sqrt_pos.2 hxy)),
    Real.log_div hz.ne' (Real.sqrt_pos.2 hxy).ne',Real.log_sqrt hxy.le,
    Real.log_mul hx.ne' hy.ne']
  linarith only [(abs_le.mp hi).2,(abs_le.mp ho).2,(abs_le.mp hf).1,
    congrArg (· * q) ha]

theorem lower :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b c t : ℕ+,
        R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
        R ≤ t → t.val ≤ C*R.val →
      ∀ᶠ n in atTop, ∀ L g : ℕ, t.val = 2*L+2*g →
        Real.exp (-(K*t.val)-ε*R.val) ≤
          Balance.fidelity (inside d a b c L g n t) (outside d a b c L g n t) := by
  obtain ⟨K,hK,h⟩ := Thermal.Pillow.bound
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR d a b c t hd hD ha hA hb hB hc hC' ht hT
  filter_upwards [hR d a b c t hd hD ha hA hb hB hc hC' ht hT] with n h₀ L g htg
  obtain ⟨⟨hi,_⟩,⟨ho,_⟩,⟨hf,_⟩⟩ := h₀
  have he := Thermal.Pillow.card_total d a b c
  rw [mul_assoc 2] at he
  refine le_trans ?_ (overlap d a b c L g n t htg)
  apply ratio (q := (t.val:ℝ)*Flat.pressure)
    (Thermal.Matrix.Z_pos ..) (Thermal.Matrix.Z_pos ..) (Flat.Z_pos ..) he
  · rw [← mul_assoc, ← div_mul_eq_mul_div]
    exact hi
  · rw [← mul_assoc, ← div_mul_eq_mul_div]
    exact ho
  rw [← mul_assoc, ← div_mul_eq_mul_div]
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four
end
