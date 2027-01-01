module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Correction

/-! A common bound on the correction norms gives one positive tolerance
and one row bound before any activity space or series has been selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset Reference Carrier MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Precision.Activity (size)
open Calibration (Adjustment Children Equivariant Series)
open scoped Classical Topology

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ D F H : ℝ} {R : Adjustment A E m r}
    {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}

structure Capacity (hc : Meet.Mixing.Interior K) (F δ H : ℝ) : Prop where
  positive : 0 < δ
  rows : 0 ≤ H
  safe : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (R : Adjustment A E m r), R.fee ≤ F → R.Safe hc δ
  bound : ∀ d z, 0 ≤ d → d ≤ δ → z ≤ F → (Fintype.card A:ℝ) * (z*d) ≤ H

theorem capacity [Nonempty A] (hc : Meet.Mixing.Interior K) (F : ℝ) :
    ∃ δ H, Capacity hc F δ H := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  let C := max F 0 + 1
  have hC : 0 < C := by unfold C; positivity
  let δ := κ/2/C
  have hd : 0 < δ := by unfold δ; positivity
  have hu : F ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨δ,(Fintype.card A:ℝ)*(C*δ),hd,by positivity,?_,?_⟩
  · intro E _ _ r R hR w a
    refine (mul_le_mul_of_nonneg_right (hR.trans hu) hd.le).trans ?_
    rw [show C*δ = κ/2 from mul_div_cancel₀ _ hC.ne']
    exact div_le_div_of_nonneg_right (h _ a) zero_le_two
  intro d z h₁ h₂ h₃
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h₃.trans hu) h₂ h₁ hC.le) (Nat.cast_nonneg _)

def enlargeSeries (s : Series β hc M D) (h : D ≤ H) : Series β hc M H where
  channel := s.channel
  interior := s.interior
  respects := s.respects
  half := s.half
  rows i w := (s.rows i w).trans (mul_le_mul_of_nonneg_right h (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
