module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed

/-! Choose a positive common activity radius after fixing the annular allowance. Smaller radii keep both the row control and the same constants. -/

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
    {a : Capacity hc F δ H} {q : Law A}

theorem Capacity.shrink (b : Capacity hc F δ H) {α : ℝ} (hp : 0 < α) (h : α ≤ δ) :
    Capacity hc F α H := by
  refine ⟨hp,b.rows,?_,fun d z hd hd' => b.bound d z hd (hd'.trans h)⟩
  intro X _ _ n S he w y
  exact (mul_le_mul_of_nonneg_left h S.fee_nonneg).trans (b.safe S he w y)

theorem Capacity.allowance [Nonempty A] (b : Capacity hc F δ H) {C : ℝ} (hp : 0 < C) :
    ∃ κ > (0:ℝ), (∀ w y, κ ≤ ((rule hc 0 w).mass y)/2) ∧
      ∃ α > (0:ℝ), α ≤ δ ∧ Capacity hc F α H ∧ F * α ≤ C * κ := by
  obtain ⟨κ,hκ,hfloor⟩ := K.positive
  let z := max F 0 + 1
  have hz : 0 < z := by unfold z; positivity
  let α := min δ (C*(κ/2)/z)
  have hα : 0 < α := lt_min b.positive (by positivity)
  have hle : α ≤ δ := min_le_left ..
  refine ⟨κ/2,by positivity,fun w y => div_le_div_of_nonneg_right (hfloor _ y) zero_le_two,
    α,hα,hle,b.shrink hα hle,?_⟩
  have hf : F ≤ z := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine (mul_le_mul_of_nonneg_right hf hα.le).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ hz).mp (min_le_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
