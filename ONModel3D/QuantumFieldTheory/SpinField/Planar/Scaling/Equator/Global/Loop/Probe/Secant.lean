module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Impulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Weight

/-! The fixed cap is exactly the difference of two averages of
the deficit. The disk root cancels since both angular windows are
weighted to the same length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {R d r M u v : ℝ} {n j : ℕ}

def long (f : ℝ → ℝ) := ∫ x in 3*angleWidth..4*angleWidth, f x

def short (n : ℕ) (f : ℝ → ℝ) :=
  (n:ℝ) * ∫ x in Loop.arc n..2*Loop.arc n, f x

theorem range_short (hn : 0 < n) :
    0 < Loop.arc n ∧ 2*Loop.arc n ≤ 3*angleWidth ∧ 4*angleWidth ≤ π/2 := by
  have h := le_mul_of_one_le_left (Lattice.angle_pos hn).le (Nat.one_le_cast.mpr hn)
  rw [Lattice.width hn] at h
  exact ⟨Lattice.angle_pos hn, by linarith only [h,angleWidth_pos],by unfold angleWidth; linarith⟩

theorem short_le_long {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 (π/2))) (hn : 0 < n) :
    short n f ≤ long f := by
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have hq : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have ha : Loop.arc n ≤ 2*Loop.arc n := by linarith only [h₁]
  have hb : 3*angleWidth ∈ Icc 0 (π/2) := ⟨h₁.le.trans (ha.trans h₂),hq.trans h₃⟩
  have hc := hf.mono (Icc_subset_Icc h₁.le (h₂.trans hb.2))
  have hd := hf.mono (Icc_subset_Icc hb.1 h₃)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ha
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le ha] : MonotoneOn f (uIcc _ _)))
    (intervalIntegrable_const (c := f (3*angleWidth)))
    (fun x hx => hf ⟨h₁.le.trans hx.1,hx.2.trans (h₂.trans hb.2)⟩ hb (hx.2.trans h₂))
  have hk := intervalIntegral.integral_mono_on (μ := volume) hq (intervalIntegrable_const (c := f (3*angleWidth)))
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hq] : MonotoneOn f (uIcc _ _)))
    (fun x hx => hf hb ⟨hb.1.trans hx.1,hx.2.trans h₃⟩ hx.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 2*Loop.arc n-Loop.arc n = Loop.arc n by ring] at hi
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 4*angleWidth-3*angleWidth = angleWidth by ring] at hk
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc,Lattice.width hn]
  exact hk

theorem primitive (h : Gap d r) (hs : StripEntropy S M)
    (hu : 0 ≤ u) (hv : v ≤ π/2) (huv : u ≤ v) :
    d*r * (∫ x in u..v, band S d r 0 π x) =
      (v-u)*(2*d*r*rootMean S r) - (entropy S d r v - entropy S d r u) := by
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [full h hs]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (h.slice_integrable hs.site ..),
    intervalIntegral.integral_const,smul_eq_mul,
    h.slice_increment hs.submod hs.translate hs.site ⟨hu,huv.trans hv⟩ ⟨hu.trans huv,hv⟩ huv]

theorem cap_eq (h : Gap (R+r) r) (hs : StripEntropy S M) (j : ℕ) :
    let f := band S (R+r) r 0 π
    cap S R r j = 16*((R+r)*r)*(long f - short (j+5) f) := by
  let n := j+5
  have hn : 0 < n := by omega
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have hq : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have ha : Loop.arc n ≤ 2*Loop.arc n := by linarith only [h₁]
  have hl := primitive h hs (show 0 ≤ 3*angleWidth by linarith only [angleWidth_pos]) h₃ hq
  have hu := primitive h hs h₁.le (h₂.trans (hq.trans h₃)) ha
  rw [show 2*Loop.arc n-Loop.arc n = Loop.arc n by ring] at hu
  rw [show 4*angleWidth-3*angleWidth = angleWidth by ring] at hl
  dsimp only [cap,impulse,Lattice.value,long,short]
  have hw := congrArg (fun x => x*(2*(R+r)*r*rootMean S r)) (Lattice.width hn)
  dsimp only [n] at hu hw
  linarith only [hl,congrArg ((↑(j+5:ℕ):ℝ)*·) hu,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
