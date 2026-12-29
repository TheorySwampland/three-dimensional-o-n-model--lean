module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.History.Geometry
public import UniqueCFT.Entropy.Repair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Turn.Actual

/-! Express each genuine cap pressure in the common signed frame. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open MeasureTheory Set Real Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Loop.Probe.Turn Loop.Probe.Front
open scoped ComplexConjugate

variable {R r u θ M : ℝ} {S : Finset Sweep.Site → ℝ}

private theorem cap_read (hs : StripEntropy S M) (he : ExteriorDecay S)
    (h : ArcLoop.Gap (R+r) r) (hu : u ∈ Icc 0 (π/2)) (θ : ℝ) :
    ArcLoop.angular S (R+r) r u θ = TwoSided.pressure S (ArcLoop.region (R+r) r 0 u)
      (ArcLoop.tracePoint (R+r) r u (ArcLoop.capRadius (R+r) r (π-θ))) := by
  rw [TwoSided.finite_pressure hs.submod hs.site he (ArcLoop.window ..)]
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (increment S 0)
  ext i
  rw [ArcLoop.mem_observed,h.cap_clock hu,h.past_iff hu,Repair.mem_env (ArcLoop.window ..)]

private theorem face_price (hf : Inner.FlipInvariant S) (j : End) (r : ℝ) (A : Set ℂ) (z : ℂ) :
    TwoSided.pressure S A (face j r z) = TwoSided.pressure S (face j r ⁻¹' A) z := by
  have hn (w : ℂ) : rotation (-1 : Circle) w = -w := by
    simp only [rotation_apply,Circle.coe_neg,Circle.coe_one,neg_one_mul]
  cases j with
  | inner =>
    let B : Set ℂ := Neg.neg ⁻¹' A
    have hp := TwoSided.pressure_motion (A := B) (B := A) S (-1) 0
      (fun w => by rw [hn,add_zero]; rfl) (conj z)
    rw [hn,add_zero] at hp
    exact hp.trans (TwoSided.pressure_reflect hf (fun _ => Iff.rfl) z)
  | outer =>
    have hp := TwoSided.pressure_motion (A := face .outer r ⁻¹' A) (B := A) S (-1)
      (Complex.mk 0 (-(2*r))) (fun w => by rw [hn]; rfl) z
    rw [hn] at hp
    exact hp

theorem trail_pressure (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (h : ArcLoop.Gap (R+r) r) (hu : u ∈ Icc 0 (π/2))
    (hθ : θ ∈ Icc 0 π) (j : End) :
    ArcLoop.angular S (R+r) r u (match j with | .inner => θ | .outer => π-θ) =
      TwoSided.pressure S (trail j R r u) (point r (-θ)) := by
  let φ := match j with | .inner => θ | .outer => π-θ
  have hv : φ ∈ Icc 0 π := by
    cases j
    · exact hθ
    exact ⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩
  have ep : point r (-θ) = face j r (point r φ) := by
    cases j <;> apply Complex.ext <;>
      simp only [φ,point,face,sin_neg,cos_neg,sin_pi_sub,cos_pi_sub,Complex.neg_re,
        Complex.neg_im,Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] <;> ring
  rw [cap_read hs he h hu,ep,face_price hf,← align_trace h u hv]
  exact (TwoSided.pressure_motion (A := ArcLoop.region (R+r) r 0 u)
    (B := face j r ⁻¹' trail j R r u) S (pivot u) ((↑(R+r-r) : ℂ)*Complex.I)
    (face_mem j h.pos R u) _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
