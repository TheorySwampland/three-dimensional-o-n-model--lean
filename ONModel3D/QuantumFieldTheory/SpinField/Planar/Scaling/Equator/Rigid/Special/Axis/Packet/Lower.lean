module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Motion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Bottom

/-! Boundary data in the reference and measured spectral spaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open Tip (skew center offset zoom)
open Plane (H wave factor turn branch)
open Poisson (squeeze transform jet)

variable {a b u R : ℝ} {T : H q →L[ℂ] H q} {θ : ℂ} {σ : Measure ℝ} {C : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hR : 0 < R) (hA : 4*R < a) (hB : 4*R < b)
    (hs : ∀ x, R ≤ |x| → g x = 0) (hg : ContDiff ℝ ∞ g)
    (hT : ∀ w : ℂ, 0 < w.im →
      T (wave q (-I*w)) = factor q w • (↑((a+b)^(q/2)) : ℂ) • wave q (-I*turn a b w))

include hq hR hA hB hs hg hT

theorem lower (t : ℝ) (hk : |skew a b (Real.exp t)| ≤ (4*R)⁻¹)
    (hr : ∀ s : ℝ, ⇑(profile q (jet q g 0 0) (skew a b (Real.exp t)) s) =ᵐ[weight q]
      fun x => Real.exp (q*s/2) • transform (squeeze q (skew a b (Real.exp t)) g)
        (Real.exp s*x)) :
    curve q a b ha hb T (start q a b g) t =
      trajectory q g (offset a b (Real.exp t)) (skew a b (Real.exp t))
        (zoom a b (Real.exp t)) := by
  let u := Real.exp t
  have hu := Real.exp_pos t
  have hn : a*u+b ≠ 0 := (add_pos (mul_pos ha hu) hb).ne'
  have he := display hq ha hb hR hA hB hs hg hT (ofReal_exp t).symm hu.ne'
    (bottom_factor t q) hn hk
  have hp := Tip.center_pos ha hb hu
  have hz : Real.exp (zoom a b u) = u/center a b u^2 := by
    rw [zoom,abs_of_pos hu,Real.exp_log (by positivity)]
  apply Lp.ext
  filter_upwards [he,phase_apply q (offset a b u)
    (profile q (jet q g 0 0) (skew a b u) (zoom a b u)),hr (zoom a b u)]
    with x hx hy hz'
  rw [hx,trajectory,hy,hz',hz,Complex.real_smul,branch,ite_eq_left hp.le,
    one_mul,one_mul,mul_assoc]

omit hT in
theorem start_norm
    (hr : ∀ s : ℝ, ⇑(profile q (jet q g 0 0) (-1/b) s) =ᵐ[weight q]
      fun x => Real.exp (q*s/2) • transform (squeeze q (-1/b) g) (Real.exp s*x)) :
    ‖vector q (start q a b g) 1‖ = ‖profile q (jet q g 0 0) (-1/b) 0‖ := by
  have he := vector_value hq (start_smooth q a hR hB hs hg)
    (start_compact q a hR hB hs) (start_positive q hR hA hB hs) (z := 1) (by simp) one_ne_zero
  refine Lp.norm_eq_norm_of_ae_eq ?_
  filter_upwards [he,hr 0] with x hx hy
  rw [hx,hy,one_mul,start_phase]
  simp [Complex.norm_exp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
