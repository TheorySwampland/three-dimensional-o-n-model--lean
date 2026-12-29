module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Squeeze.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact Fourier window read from the transformed analytic packet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (past skew center offset zoom)
open Plane (H wave factor turn branch)
open Poisson (squeeze transform)

variable {a b u R : ℝ}

theorem convert_window (q : ℝ) (hR : 0 < R) (ha : 4*R < a) (hb : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) (hg : Continuous g) (hu : u ≠ 0)
    (hn : a*u+b ≠ 0) (hk : |skew a b u| ≤ (4*R)⁻¹) (r : ℝ) :
    ↑(|u|^(q/2)) * ↑((Tip.unit a b)^(q/2)) *
      (∫ y : ℝ, (start q a b g y:ℂ) * kernel a b q ((↑(Tip.unit a b*u) : ℂ)*y) r) =
    branch q (center a b u) * Complex.exp (I * ↑(offset a b u) * r) *
      ↑(Real.exp (q * zoom a b u / 2)) *
        transform (squeeze q (skew a b u) g) ((u/center a b u^2)*r) := by
  let d := Tip.unit a b
  rw [start_translate q a b g (fun y => kernel a b q ((↑(d*u) : ℂ)*y) r),
    Poisson.squeeze_change q hR hs hg (small hR hb)
      (fun y => kernel a b q ((↑(d*u) : ℂ)*(↑(Tip.join a b+y))) r),
    transform,Poisson.squeeze_change q hR hs hg hk
      (fun y => Complex.exp (I * Complex.ofReal ((u/center a b u^2)*r) * y)),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : |x| ≤ R
  · have hi := point hR ha hb (abs_le.mp hx)
    have ha' : 0 < a := by linarith only [hR,ha]
    have hb' : 0 < b := by linarith only [hR,hb]
    have he := congrArg (fun s : ℂ => (g x:ℂ) * s)
      (resolve ha' hb' hi hn (Poisson.denom hR hk hx) hu q r)
    dsimp only [d]
    rw [← ofReal_mul (Tip.unit a b*u),mul_comm (Tip.unit a b) u,
      mul_assoc u (Tip.unit a b),Tip.past_eq ha' hb' hi]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using he
  simp only [hs x (not_le.mp hx).le,ofReal_zero,zero_mul,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
