module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Lower

/-! On the upper edge the translated profile has reversed frequency.
Its norm depends only on the absolute frequency and the real skew. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open scoped Real

private theorem abs_value (g : ℝ → ℝ) (u v : ℝ) :
    ‖Poisson.transform g (u*v)‖ = ‖Poisson.transform g (|u| * v)‖ := by
  by_cases h : 0 ≤ u
  · rw [abs_of_nonneg h]
  rw [abs_of_neg (not_le.mp h),neg_mul,← value_real,← value_real,ofReal_neg,negative,norm_conj]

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

theorem edge_cost (h : σ ≤ ENNReal.ofReal C • weight q)
    (hz : Complex.exp z = u) (hu : u ≠ 0)
    (hn : a*u+b ≠ 0) (hk : |skew a b u| ≤ (4*R)⁻¹)
    (hr : ∀ s : ℝ, ⇑(profile q (jet q g 0 0) (skew a b u) s) =ᵐ[weight q]
      fun x => Real.exp (q*s/2) • transform (squeeze q (skew a b u) g) (Real.exp s*x)) :
    ‖transfer q h (curve q a b ha hb T (start q a b g) z)‖ ^ 2 =
      cost q h g (skew a b u) (zoom a b u) := by
  obtain ⟨θ,hθ,hf⟩ := upper_factor q hz
  have he := display hq ha hb hR hA hB hs hg hT hz hu hf hn hk
  have hm := Measure.absolutelyContinuous_of_le_smul h
  have hv : Real.exp (zoom a b u) = |u / center a b u^2| := by
    have hd := sq_pos_of_ne_zero (Tip.center_ne ha hb hn)
    rw [zoom,Real.exp_log (div_pos (abs_pos.mpr hu) hd),abs_div,abs_of_pos hd]
  rw [cost]
  refine congrArg (· ^ 2) (Lp.norm_eq_norm_of_ae_eq ?_)
  filter_upwards [transfer_apply q h (curve q a b ha hb T (start q a b g) z),
    transfer_apply q h (profile q (jet q g 0 0) (skew a b u) (zoom a b u)),
    hm.ae_eq he,hm.ae_eq (hr (zoom a b u))] with x hx hy hx' hy'
  rw [hx,hy,hx',hy',hv]
  simp only [norm_mul,hθ,one_mul,Plane.branch_norm,norm_smul,norm_real]
  rw [abs_value _ (u / center a b u^2) x]
  simp [Complex.norm_exp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
