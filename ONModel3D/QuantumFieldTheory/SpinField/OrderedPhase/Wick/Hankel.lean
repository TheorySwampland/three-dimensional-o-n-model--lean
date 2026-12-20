module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import NonzeroQFT.HankelSpectrum
import NonzeroQFT.HankelLaplace

/-! Positive time analyticity of a bounded real Hankel kernel. As in
Critical.Rotation.TimeLaw, use each reciprocal integer mesh and the
common Laplace extension. The real quadratic forms suffice here. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

theorem analyticOnNhd_of_hankel {F : ℝ → ℝ}
    (hp : ∀ (ι : Type) [Fintype ι] (c s : ι → ℝ), (∀ i, 0 ≤ s i) →
      0 ≤ ∑ i, ∑ j, c i * c j * F (s i + s j))
    (hc : ContinuousOn F (Ici 0)) (hb : ∃ B : ℝ, ∀ t, 0 ≤ t → |F t| ≤ B) :
    AnalyticOnNhd ℝ F (Ioi 0) := by
  obtain ⟨B, hB⟩ := hb
  have hm (k : ℕ) : HankelPositive (fun n : ℕ => F (n / (k : ℝ))) := by
    intro ι _ d c n
    let s (i : ι) := ((n : ℝ) / 2 + d i) / k
    have hs (i : ι) : 0 ≤ s i := by unfold s; positivity
    have he (i j : ι) : s i + s j = ((n + d i + d j : ℕ) : ℝ) / k := by
      simp only [s, Nat.cast_add]
      ring
    simpa only [he] using hp ι c s hs
  obtain ⟨_, G, _, hG, hr, _⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments hc
    (fun k _ => (hm k).exists_hausdorff_measure ⟨B, fun n => hB _ (by positivity)⟩)
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  intro t ht
  have ha : AnalyticAt ℂ G t := hG.analyticOnNhd ho t ht
  apply ha.re_ofReal.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  rw [hr u (le_of_lt hu), Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
