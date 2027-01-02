module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Comparison

/-! The square root scale contains all fixed multiples of the visit and preserves half of its logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Filter Asymptotics Real Meet
open scoped Topology Classical

variable {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {T : ℕ → ℕ} {D B : ℕ}
    {X : Type} [NormedAddCommGroup X] {d : ℕ → X}

def rootScale (w : ℕ → ℝ) := fun s => Real.sqrt (w s)

theorem root_pos (hw : PositiveScale l w) : PositiveScale l (rootScale w) := by
  refine ⟨hw.pos.mono (fun _ h => Real.sqrt_pos.mpr h),?_⟩
  have hs := hw.zero.sqrt
  rw [Real.sqrt_zero] at hs
  exact hs

theorem root_eq (hw : PositiveScale l w) :
    ∀ᶠ s in l, rootScale w s ^ 2 = w s :=
  hw.pos.mono fun _ h => Real.sq_sqrt h.le

theorem root_bound (hw : PositiveScale l w) (C : ℝ) :
    ∀ᶠ s in l, C * w s ≤ rootScale w s := by
  have h := (root_pos hw).zero.const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one,root_eq hw,(root_pos hw).pos]
    with s hs he hp
  exact (congrArg (C * ·) he.symm).trans_le (by
    rw [sq,← mul_assoc]
    exact mul_le_of_le_one_left hp.le hs)

theorem root_direction (hw : PositiveScale l w) (hd : d =O[l] w) (C : ℝ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ C*w s →
      ‖d s+x‖ ≤ rootScale w s ∧ ‖x‖ ≤ rootScale w s := by
  obtain ⟨c,hc⟩ := hd.bound
  filter_upwards [hc,root_bound hw C,root_bound hw (c+C),hw.pos] with s hs hh hu hp x hx
  rw [Real.norm_of_nonneg hp.le] at hs
  exact ⟨(norm_add_le _ _).trans ((add_le_add hs hx).trans (by rwa [← add_mul])),
    hx.trans hh⟩

theorem dominates (hw : PositiveScale l w) {v : ℕ → ℝ} (hv : v =O[l] w) :
    ∀ᶠ s in l, v s ≤ rootScale w s := by
  obtain ⟨c,hc⟩ := hv.bound
  filter_upwards [hc,root_bound hw c,hw.pos] with s hs hh hp
  rw [Real.norm_of_nonneg hp.le] at hs
  exact (le_abs_self _).trans (hs.trans hh)

theorem overlap (hw : PositiveScale l w) :
    ∀ᶠ s in l, window (rootScale w) s ≤ window w s ∧
      window w s ≤ 2 * window (rootScale w) s := by
  filter_upwards [hw.pos,hw.large] with s hs hh
  unfold Meet.window rootScale at *
  rw [Real.log_sqrt hs.le]
  constructor <;> linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
