module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a symmetric finite experiment at any requested
accuracy. The same experiment works for the blank input and for
all sufficiently large tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory NonGaussian Critical StatisticalMechanics Filter
open Recovery.Letter
open Piece (Row Heights slope slope_pos)
open Quantize (Plan)
open Restart.Symmetry (shifted report Adapted shifted_action)
open Recovery.Layer.Match.Draw (variation)
open Recovery.Layer.Match.Stair (Region)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {q r l : ℕ} {ν : ProbabilityMeasure Ω} {m b : ℝ}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

def Sample (ν : ProbabilityMeasure Ω) (P : Plan H (volume : Measure (Heights q)))
    (m b : ℝ) (f : Row q r → RealTest) (R : Piece.Vector q r → Law (P.Alphabet (Row q r × Fin 2)))
    (l : ℕ) : Prop :=
  ∀ {μ : ProbabilityMeasure Ω} {c i : Site}, Region μ c l i →
    (∫ σ, variation (R (Bump.raw ν c l f i σ)) ((Draw.grid P ν c l r m).read σ i)
      ∂μ.toMeasure) ≤ b

structure Samples (ν : ProbabilityMeasure Ω) (P : Plan H (volume : Measure (Heights q)))
    (m b : ℝ) (f : Row q r → RealTest) (R : Piece.Vector q r → Law (P.Alphabet (Row q r × Fin 2))) :
    Prop where
  blank : variation (R 0) (Piece.rule P r m 0) ≤ b
  sampled : ∀ᶠ l : ℕ in atTop, Sample ν P m b f R l

theorem smooth (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hr : 0 < r) (hm : 0 < m)
    (hb : 0 < b) :
    ∃ d > (0:ℝ), ∀ {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
      (P : Plan H (volume : Measure unitInterval)),
      Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ ≤ d →
      ∃ (f : Row q r → RealTest) (n : ℕ) (s : ℝ), 0 < s ∧
        (∃ t > (0:ℝ), Bump.Shape t f) ∧
        Adapted f (Harmonic.rule (shifted P q r m) n s) (report P q r) ∧
        Samples ν (P.power (Piece.Index q)) m b f (Harmonic.rule (shifted P q r m) n s) := by
  let C := 3 + (Fintype.card (Row q r × Fin 2):ℝ) + slope q r m
  have hs := slope_pos q r hm
  have hC : 2 ≤ C := by
    unfold C
    linarith only [hs,Nat.cast_nonneg (α := ℝ) (Fintype.card (Row q r × Fin 2))]
  have hc := two_pos.trans_le hC
  let d := min 1 (b/C)
  have hd : 0 < d := lt_min one_pos (div_pos hb hc)
  have hh : cost q r m d ≤ b := (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨t,f,ht,hf,hg,hx⟩ := profiles hν hq hr hd
  refine ⟨d,hd,?_⟩
  intro H _ _ _ P hp
  obtain ⟨n,s,hs',h⟩ := harmonic P hm hq hr hd hp
  refine ⟨f,n,s,hs',⟨t,ht,hf⟩,⟨hg,fun g => Restart.Symmetry.Signed.harmonic (shifted_action P q r m g) n s⟩,?_,?_⟩
  · have h₀ := h 0
    rw [Bump.channel,smul_zero,norm_zero,add_zero] at h₀
    exact h₀.trans ((mul_le_mul_of_nonneg_left hC hd.le).trans hh)
  filter_upwards [hx] with l hl μ c i hμ
  exact (approximation hν hm hd (min_le_left _ _) h hμ (hl hμ)).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
