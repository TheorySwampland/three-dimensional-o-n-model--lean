module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Side

/-! Replace the two averages in the endpoint term by the shortest
and longest histories and pay only a fixed unweighted integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {M R d r a b u v : ℝ} {n : ℕ}

def price (S : Finset Sweep.Site → ℝ) (u b R r : ℝ) :=
  r^2 * ends S (R+r) r u b

theorem arc_mem (hn : 0 < n) : Loop.arc n ∈ Icc 0 (π/2) := by
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  exact ⟨h₁.le,by linarith only [h₁,h₂,h₃,angleWidth_pos]⟩

theorem price_nonneg (h : Gap (R+r) r) (hs : StripEntropy S M) (hu : u ∈ Icc 0 (π/2))
    (b : ℝ) : 0 ≤ price S u b R r :=
  mul_nonneg (sq_nonneg _) (add_nonneg (integral_nonneg (gap_nonneg h hs hu))
    (integral_nonneg (gap_nonneg h hs hu)))

theorem extreme {f : ℝ → ℝ} (hf : MonotoneOn f (Icc 0 (π/2))) (hn : 0 < n) :
    long f - short n f ≤ angleWidth * (f (π/2) - f (Loop.arc n)) := by
  obtain ⟨h₁,h₂,h₃⟩ := range_short hn
  have ha : Loop.arc n ≤ 2*Loop.arc n := by linarith only [h₁]
  have hb : 2*Loop.arc n ≤ π/2 := by linarith only [h₂,h₃,angleWidth_pos]
  have hc := hf.mono (Icc_subset_Icc h₁.le hb)
  have hd : 0 ≤ 3*angleWidth := by linarith only [angleWidth_pos]
  have he : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  have hg := hf.mono (Icc_subset_Icc hd h₃)
  have hi := intervalIntegral.integral_mono_on (μ := volume) ha
    (intervalIntegrable_const (c := f (Loop.arc n)))
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le ha] : MonotoneOn f (uIcc _ _)))
    (fun x hx => hc ⟨le_rfl,ha⟩ hx hx.1)
  have hj := intervalIntegral.integral_mono_on (μ := volume) he
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le he] : MonotoneOn f (uIcc _ _)))
    (intervalIntegrable_const (c := f (π/2)))
    (fun x hx => hf (Icc_subset_Icc hd h₃ hx) ⟨(half_pos pi_pos).le,le_rfl⟩ (hx.2.trans h₃))
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 2*Loop.arc n-Loop.arc n = Loop.arc n by ring] at hi
  rw [intervalIntegral.integral_const,smul_eq_mul,
    show 4*angleWidth-3*angleWidth = angleWidth by ring] at hj
  have hh := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)
  rw [← mul_assoc,Lattice.width hn] at hh
  rw [mul_sub]
  exact sub_le_sub hj hh

theorem edges_le (h : Gap (R+r) r) (hs : StripEntropy S M)
    (hd : R+r ≤ 3*r) (ha : a ∈ Icc 0 (π/2)) (hb : a ≤ b) (j : ℕ) :
    edges S R r a j ≤ 48 * angleWidth * a * price S (Loop.arc (j+5)) b R r := by
  have hn : 0 < j+5 := by omega
  have hu := arc_mem hn
  have hp := extreme (rim_mono h hs ha) hn
  have hh := hp.trans (mul_le_mul_of_nonneg_left (rim_le h hs hu ha.1 hb) angleWidth_pos.le)
  have he : 0 ≤ ends S (R+r) r (Loop.arc (j+5)) b :=
    add_nonneg (integral_nonneg (gap_nonneg h hs hu)) (integral_nonneg (gap_nonneg h hs hu))
  have hc : 0 ≤ 16*((R+r)*r) := mul_nonneg (by norm_num) (mul_pos h.large h.pos).le
  apply (mul_le_mul_of_nonneg_left hh hc).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd h.pos.le) (by norm_num : (0:ℝ) ≤ 16))
      (mul_nonneg angleWidth_pos.le (mul_nonneg ha.1 he))).trans_eq
  rw [price]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Tip
end
