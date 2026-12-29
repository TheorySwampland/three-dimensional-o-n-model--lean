module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Representative

/-! Charge the straight cut at its physical angle before making
the null-set change to an ordered radial representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Shoulder UniqueCFT.Selection.WingMotion
open Probe Probe.Straight
open Potential.Radial (armDifference)

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

variable {B A : ℝ} {b : ℕ → ℝ} {U : ℕ → ℝ → ℝ}
    {D : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}

theorem expense (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hu : Shoulder S (freeSlope S) b U) (hl : Leakage S b)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ A) : Expense S (freeSlope S) b := by
  obtain ⟨C,hC,hC'⟩ := strip_bound hs hx
  intro k
  obtain ⟨P,hP,hP'⟩ := hu.sum k
  obtain ⟨F,hF,hF'⟩ := hl k
  let V := volume.real (Potential.band k)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨P + F + V*C,fun j t => ∫ s in Potential.band k, U j (t+s),
    fun _ _ => integral_nonneg fun _ => hu.nonneg _ _,?_,?_⟩
  · intro m t
    rw [← integral_finsetSum _ (fun j _ => hu.localCost j t k)]
    have hle : P ≤ P + F + V*C := by linarith only [hF,mul_nonneg hV hC]
    exact (hP' m t).trans (mul_le_mul_of_nonneg_right hle
      (add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m)))))
  filter_upwards [hu.bound,hF',(hb.small.mono_right nhdsWithin_le_nhds).eventually_le_const
    zero_lt_one] with j hj hf hsmall t
  have hp := (hb.valid j).1
  have he : b j ≤ b j ^ (1/32:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hp hsmall
      (by norm_num : (1/32:ℝ) ≤ 1)
  refine (hu.window hs hC hC' hp hj (slope_local hs _ t k)).trans ?_
  have hc := mul_le_mul_of_nonneg_left he (mul_nonneg hV hC)
  have hv := mul_nonneg hP (rpow_nonneg hp.le (1/32:ℝ))
  unfold V at *
  linarith only [hf t,hc,hv]

/-- Signed comparison at the actual polygon angles before replacing
the free slope by the diagonal representative. -/
def Reverse (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k, ∃ H : ℝ, ∀ᶠ l : ℕ in atTop, ∀ t v : ℝ,
    0 < v → v ≤ (π/l)^8 →
    Potential.Radial.signed k (fun s => freeSlope S (π/l) (t+s))
      (armDifference (arm S) (Tube.reading S) v t) ≤ H * √(π/l)

theorem estimate (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hd : Potential.Slide.DiagonalLaw D Φ (freeSlope S) B)
    (hu : Shoulder S (freeSlope S) b U) (hl : Leakage S b)
    (hx : ∀ᶠ t in atTop, Tube.reading S t ≤ A) (hp : Reverse S) :
    Potential.Radial.Estimate (arm S) (Tube.reading S) (Potential.Slide.ordered D Φ) b B := by
  refine hd.estimate hb (Straight.integrable hs) (fun _ _ => slope_local hs _) ?_ hp
  intro k
  obtain ⟨C,u,hn,hm,he⟩ := expense hs hb hu hl hx k
  refine ⟨C,u,hn,hm,?_⟩
  filter_upwards [he] with j hj t
  exact (shortfall_le hs (hb.valid j).1 (slope_local hs _ t k)).trans (hj t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
