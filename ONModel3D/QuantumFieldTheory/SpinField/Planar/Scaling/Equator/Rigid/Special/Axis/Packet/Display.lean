module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Change
import Mathlib.Tactic.Ring

/-! Real and upper edge formulas with their exact common phase. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (skew center offset zoom)
open Plane (H wave factor turn branch)
open Poisson (squeeze transform)

variable {a b u R : ℝ} {T : H q →L[ℂ] H q} {θ : ℂ}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hA : 4*R < a) (hB : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) (hg : ContDiff ℝ ∞ g)
    (hT : ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w))

include hq hR hA hB hs hg hT

theorem display (hz : Complex.exp z = u) (hu : u ≠ 0)
    (hθ : Complex.exp (z * (q/2:ℝ)) = θ * ↑(|u|^(q/2)))
    (hn : a*u+b ≠ 0) (hk : |skew a b u| ≤ (4*R)⁻¹) :
    ⇑(curve q a b ha hb T (start q a b g) z) =ᵐ[weight q] fun x : ℝ =>
      θ * (branch q (center a b u) * Complex.exp (I * ↑(offset a b u) * x) *
        ↑(Real.exp (q * zoom a b u / 2)) *
          transform (squeeze q (skew a b u) g) ((u/center a b u^2)*x)) := by
  have he := curve_real hq ha hb (start_smooth q a hR hB hs hg)
    (start_compact q a hR hB hs) (start_positive q hR hA hB hs)
    hT hz hu (pole q hR hA hB hs hn hk)
  filter_upwards [he] with x hx
  rw [hx,hθ,mul_assoc θ,mul_assoc θ,convert_window q hR hA hB hs hg.continuous hu hn hk]

omit hq hR hA hB hs hg hT in
theorem bottom_factor (t q : ℝ) :
    Complex.exp ((t:ℂ) * (q/2:ℝ)) = (1:ℂ) * ↑(|Real.exp t|^(q/2)) := by
  rw [one_mul,abs_of_pos (Real.exp_pos _),← ofReal_mul,← ofReal_exp,Real.exp_mul]

omit hq hR hA hB hs hg hT in
theorem upper_factor {z : ℂ} {u : ℝ} (q : ℝ) (hz : Complex.exp z = u) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧
      Complex.exp (z * (q/2:ℝ)) = θ * ↑(|u|^(q/2)) := by
  let X := Complex.exp (z * (q/2:ℝ))
  have hn : ‖X‖ = |u|^(q/2) := by
    rw [← Real.norm_eq_abs,← norm_real,hz.symm,norm_exp]
    rw [norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.exp_mul]
  have hp : 0 < ‖X‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  refine ⟨X/↑‖X‖,?_,?_⟩
  · rw [norm_div,norm_real,Real.norm_of_nonneg hp.le,div_self hp.ne']
  rw [← hn,div_mul_cancel₀ _ (ofReal_ne_zero.mpr hp.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
