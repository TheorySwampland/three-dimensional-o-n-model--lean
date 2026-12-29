module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Power
import Mathlib.Tactic.Ring

/-! Cancellation of the chart weights on a compact real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (center skew past offset zoom)
open Plane (branch)

variable {a b u x : ℝ}

theorem branch_eq (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (-a) b) (hn : a*u+b ≠ 0) (hs : 0 < 1 + skew a b u*x) (q : ℝ) :
    branch q (1+u*past a b x) = branch q (center a b u) := by
  have h : 0 < (a+b)/(b-x) := div_pos (add_pos ha hb) (sub_pos.mpr hx.2)
  simp only [Tip.split ha hb hx hn,branch,
    mul_nonneg_iff_of_pos_right hs,mul_nonneg_iff_of_pos_left h]

theorem turn_eq (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (-a) b) (hn : a*u+b ≠ 0) (hs : 0 < 1 + skew a b u*x) :
    Plane.turn a b (↑(u*past a b x)) = ↑(offset a b u) +
      ↑(u/center a b u^2) * ↑(x/(1+skew a b u*x)) := by
  rw [← ofReal_mul,← ofReal_add,← Tip.position ha hb hx hn hs]
  simp only [ofReal_div,ofReal_sub,ofReal_mul,ofReal_add,ofReal_one,Plane.turn]

theorem resolve (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Ioo (-a) b) (hn : a*u+b ≠ 0) (hs : 0 < 1 + skew a b u*x)
    (hu : u ≠ 0) (q r : ℝ) :
    ↑(|u|^(q/2)) * ↑((Tip.unit a b)^(q/2)) *
      (↑((1+(-1/b)*x)^(-q)) * kernel a b q (↑(u*past a b x)) r) =
    branch q (center a b u) * Complex.exp (I * ↑(offset a b u) * r) *
      ↑(Real.exp (q*zoom a b u/2)) *
      (↑((1+skew a b u*x)^(-q)) *
        Complex.exp (I * ↑((u/center a b u^2)*r) * ↑(x/(1+skew a b u*x)))) := by
  have he := congrArg Complex.ofReal (Tip.power ha hb hx hn hs hu q)
  simp only [ofReal_mul] at he
  rw [kernel,Plane.factor_real,branch_eq ha hb hx hn hs,turn_eq ha hb hx hn hs,
    mul_add,add_mul,Complex.exp_add,ofReal_mul]
  rw [show I * (↑(u / center a b u ^ 2) * ↑(x / (1 + skew a b u * x))) * ↑r =
    I * (↑(u / center a b u ^ 2) * ↑r) * ↑(x / (1 + skew a b u * x)) by ring]
  conv_rhs => rw [mul_assoc,← mul_assoc (↑(Real.exp _) : ℂ),← he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
