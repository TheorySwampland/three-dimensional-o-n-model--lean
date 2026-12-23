module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Mass

/-! Windows are bounded, have compact support and can be moved. The tent of radius r is the window of the short legs. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone

open MeasureTheory Filter State
open Height.Wave (Space)
open scoped Topology
variable {f g : Space → ℝ} {r s t : ℝ} {p x : Space}

theorem State.Window.compact (h : Window f r) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) r) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hn
  exact hx (h.outside x (not_le.mp hn))

theorem State.Window.capped (h : Window f r) : ∃ C : ℝ, 0 < C ∧ ∀ x, f x ≤ C := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.continuous
  exact ⟨|C|+1,by positivity,fun x => (le_abs_self _).trans
    ((hC x).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))⟩

theorem State.Window.uniform (h : Window f r) : UniformContinuous f :=
  h.compact.uniformContinuous_of_continuous h.continuous

theorem State.Window.widen (h : Window f r) (hs : r ≤ s) : Window f s :=
  ⟨h.continuous,h.nonneg,fun x hx => h.outside x (hs.trans_lt hx)⟩

/-- Move the centre of a window to p. -/
def Full.shift (p : Space) (f : Space → ℝ) (x : Space) : ℝ := f (x-p)

theorem State.Window.moved (h : Window f r) (hp : ‖p‖ ≤ s) (hr : r+s ≤ t) : Window (Full.shift p f) t := by
  refine ⟨h.continuous.comp (continuous_id.sub continuous_const),fun _ => h.nonneg _,fun x hx =>
    h.outside _ ?_⟩
  have := norm_sub_norm_le x p
  linarith

theorem State.Window.integrable (h : Window f r) : Integrable f :=
  h.continuous.integrable_of_hasCompactSupport h.compact

theorem State.Window.integrable_measure (h : Window f r) (k : Measure Space) [IsFiniteMeasure k] :
    Integrable f k :=
  h.continuous.integrable_of_hasCompactSupport h.compact

theorem State.Window.mul_const (h : Window f r) (hc : 0 ≤ s) : Window (fun x => s * f x) r :=
  ⟨continuous_const.mul h.continuous,fun x => mul_nonneg hc (h.nonneg x),
    fun x hx => by rw [h.outside x hx,mul_zero]⟩

/-- The tent of radius r. -/
def Full.tent (r : ℝ) (x : Space) : ℝ := max 0 (r-‖x‖)

theorem Full.tent_window (r : ℝ) : Window (Full.tent r) r :=
  ⟨by unfold Full.tent; fun_prop,fun _ => le_max_left ..,fun x hx => max_eq_left (by linarith)⟩

theorem Full.tent_mono (h : r ≤ s) (x : Space) : Full.tent r x ≤ Full.tent s x :=
  max_le_max le_rfl (sub_le_sub_right h _)

theorem Full.tent_le (r : ℝ) (hr : 0 ≤ r) (x : Space) : Full.tent r x ≤ r :=
  max_le hr (sub_le_self _ (norm_nonneg _))

/-- A Full.tent seen from a nearby centre lies below a slightly larger tent. -/
theorem Full.tent_move (r : ℝ) (x y : Space) : Full.tent r x ≤ Full.tent (r+‖x-y‖) y := by
  refine max_le_max le_rfl ?_
  have := norm_sub_norm_le y x
  rw [norm_sub_rev] at this
  linarith

theorem Full.tent_pos (h : ‖x‖ < r) : 0 < Full.tent r x := lt_max_of_lt_right (sub_pos.mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone
end
