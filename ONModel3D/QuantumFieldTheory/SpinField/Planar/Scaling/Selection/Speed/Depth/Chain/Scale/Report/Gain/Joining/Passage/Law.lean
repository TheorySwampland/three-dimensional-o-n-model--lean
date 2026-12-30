module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Tactic.Positivity

/-! Calibration from the one-site potential identity in a positive
homogeneous law with a uniform complete annulus estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open scoped Classical

namespace Passage

theorem of_potential {c C κ d D : ℝ} (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ)
    {k : ℕ} (hk : 0 < k) (hd : 0 < d) (hD : 0 < D) :
    ∃ r > (0:ℝ), ∃ M > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (_ : Lower p κ) (h : Homogeneous p) {f : ∀ r, Word A r → ℝ},
      Annular p c C → Potential h f → Decays p (2*k) d D f → Relative.Calibrated p k r M f := by
  obtain ⟨B,hB,hb⟩ := layer_budget hd
  obtain ⟨D',hD',r,hr,hcost⟩ := energy_rate k hk hB hD hd
  obtain ⟨b,hb',M,hM,hw⟩ := vector hc hC hκ hk (6*k) hr hD'
  refine ⟨min d b,lt_min hd hb',max D M,hD.trans_le (le_max_left _ _),?_⟩
  intro A _ _ _ _ p hp h f hs hg hf
  refine ⟨hf.mono le_rfl (min_le_left _ _) (le_max_left _ _),?_⟩
  intro _ m n hm hn
  have hk' : 2 ≤ 2*k := by omega
  have hm' : m ≤ n := by omega
  obtain ⟨he,hY,hY'⟩ := hb h hk' hD hf hm'
  let Y := reserve h f m n
  let X := (Hilbert.tests p).expand (box n) (energy f n) + Y
  obtain ⟨hi,hE⟩ := tail_moment Y (energy f n) hk hY
  obtain ⟨hl,hu⟩ := hcost n
  refine le_trans (hw hp hs hm hn (energy f n) X ?_ (Potential.supplies h hd hk' hf hg hm)
    hi (hE.trans ((pow_le_pow_left₀ lpNorm_nonneg hY' k).trans hu)))
    (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (hM.le.trans (le_max_right _ _)))
  rw [word_moment (positive hp hκ) _ _ (show 0 < 2*k by omega),expand_energy h f n]
  exact (pow_le_pow_left₀ lpNorm_nonneg he _).trans hl

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
