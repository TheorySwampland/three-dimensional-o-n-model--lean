module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A common lower bound lets fixed-angle lower tests pass under
the average. Clipping each experiment at the desired test gives
dominated convergence without convergence of the experiment itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set
open scoped Topology

def Floor (d : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ a in atTop, ∀ c ∈ Ioo (0 : ℝ) 1, B ≤ d a c

def Below (d : ℝ → ℝ → ℝ) (c r : ℝ) : Prop :=
  ∀ b < r, ∀ᶠ a in atTop, b < d a c

variable {d : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {c r r' : ℝ}

theorem Below.mono (hr : Below d c r) (hle : r' ≤ r) : Below d c r' :=
  fun b hb => hr b (hb.trans_le hle)

private theorem clip_bound {x y B : ℝ} (h : B ≤ y) : ‖min x y‖ ≤ ‖x‖ + |B| := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · apply le_min
    · linarith only [neg_le_abs x, abs_nonneg B]
    · linarith only [neg_le_abs B, h, abs_nonneg x]
  · exact (min_le_left _ _).trans ((le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg B)))

theorem Floor.integral (hb : Floor d) (hu : UpperTest d) (hi : Integrable f angle)
    (hf : ∀ c ∈ Ioo (0 : ℝ) 1, Below d c (f c)) (hz : r < ∫ c, f c ∂angle) :
    ∀ᶠ a in atTop, r < average (d a) := by
  obtain ⟨B, hB⟩ := hb
  have hd : ∀ᶠ a in atTop, Integrable (d a) angle :=
    (hu 1 one_pos).mono fun _ ha => integrable_angle.mpr ha.1
  have ht : Tendsto (fun a => ∫ c, min (f c) (d a c) ∂angle) atTop (𝓝 (∫ c, f c ∂angle)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun c => ‖f c‖ + |B|)
      (hd.mono fun _ ha => (hi.inf ha).aestronglyMeasurable)
      (hB.mono fun _ ha => interior.mono fun _ hc => clip_bound (ha _ hc))
      (hi.norm.add (integrable_const _)) ?_
    filter_upwards [interior] with c hc
    refine tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩
    · exact (hf c hc b h).mono fun _ ha => lt_min h ha
    exact Eventually.of_forall fun _ => (min_le_left _ _).trans_lt h
  filter_upwards [hd, ht.eventually_const_lt hz] with a ha h
  rw [← integral_angle]
  exact h.trans_le (integral_mono (hi.inf ha) ha fun _ => min_le_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
