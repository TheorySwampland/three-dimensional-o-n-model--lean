module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Expose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every failed prefix spends a fixed amount of the unit budget.
A single prefix therefore works against all opposite tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Screen (output ByPanel)

variable {ν : ProbabilityMeasure Ω} {X t δ ε : ℝ} {L R Y : Ramp.Panel} {k : ℕ}

structure Sequence (ν : ProbabilityMeasure Ω) (X : ℝ) (L R Y : Ramp.Panel) (δ t : ℝ)
    (k : ℕ) (A B W : ℕ → Ramp.Panel) : Prop where
  part : ∀ j ≤ k, Part (A j) Y
  disjoint : ∀ j < k, Disjoint (A j).support (B j).support
  keep : ∀ j < k, Part (A j) (A (j+1))
  add : ∀ j < k, Part (B j) (A (j+1))
  test : ∀ j < k, Part L (W j)
  past : ∀ j < k, Part (A j) (W j)
  exposes : ∀ j < k, Exposes ν X (W j) R (B j) δ t

theorem Sequence.byPanel {A B W : ℕ → Ramp.Panel} (h : Sequence ν X L R Y δ t k A B W)
    (ht : 0 ≤ t) (he : 2*δ ≤ ε) (hk : 1 < k * t^2) : ByPanel ν X Y R L ε := by
  intro F hf
  by_contra! hfail
  have step (j : ℕ) (hj : j ≤ k) :
      ∃ q : Query (A j), Test q 1 ∧
        j*t^2 ≤ ∫ σ, score X (A j) (output X L F) q σ ∂ν.toMeasure := by
    induction j with
    | zero =>
      refine ⟨fun _ => 0,⟨measurable_const,fun _ => by simp⟩,?_⟩
      simp [score, output, Gaussian.smooth]
    | succ j ih =>
      obtain ⟨q,hq,hw⟩ := ih (by omega)
      obtain ⟨q',hq',hp⟩ := (h.part j (by omega)).lift X hq
      obtain ⟨Z,hz,hu⟩ := hfail q' hq'
      rw [hp] at hu
      obtain ⟨b,hb,hl⟩ := improve (h.test j hj) (h.past j hj) (h.disjoint j hj)
        (h.keep j hj) (h.add j hj) ht (h.exposes j hj) he hf hq hz hu
      refine ⟨b,hb,?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add_left hw _).trans hl
  obtain ⟨q,hq,hw⟩ := step k le_rfl
  have hb := integral_mono (score_integrable ν X (Screen.test X hf) hq)
    (integrable_const (1:ℝ)) (score_le X (Screen.test X hf) hq)
  rw [integral_const,probReal_univ,one_smul] at hb
  exact hk.not_ge (hw.trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
