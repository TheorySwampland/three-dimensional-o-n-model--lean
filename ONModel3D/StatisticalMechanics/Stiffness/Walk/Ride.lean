module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Course
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The values of a function along one stay. If the derivative in the angle at a site
is bounded below by the equation of the paths, the value at the start is at most
the mean value after one jump and the loss during the stay. The converse holds
for a solution, continuity/scalar-variance/potential.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set ProbabilityTheory Filter
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal Topology Classical

variable {N : ℕ+} {β B : ℝ} {E : Axes N} {x y : Site} {θ : ℝ} {η : SpinConfiguration N}
  {W r : Site → SpinConfiguration N → ℝ}

/-- The derivative which the equation of the paths prescribes. -/
def drift (β : ℝ) (E : Axes N) (W r : Site → SpinConfiguration N → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  (∑ y ∈ adjacent x, rate β E x y η * (W x η - W y η)) / speed β E x η - r x η

/-- A function whose derivative at x is at least the one of the equation. -/
def Below (β : ℝ) (E : Axes N) (W r : Site → SpinConfiguration N → ℝ) (x : Site) : Prop :=
  ∀ η ∈ inner β E, ∃ D, HasDerivAt (fun θ => W x (swirlAt E x θ η)) D 0 ∧ drift β E W r x η ≤ D

/-- A solution of the equation at x. -/
def Solves (β : ℝ) (E : Axes N) (W r : Site → SpinConfiguration N → ℝ) (x : Site) : Prop :=
  ∀ η ∈ inner β E, HasDerivAt (fun θ => W x (swirlAt E x θ η)) (drift β E W r x η) 0

theorem Solves.below (h : Solves β E W r x) : Below β E W r x :=
  fun η hη => ⟨_, h η hη, le_rfl⟩

/-- The rate of the gain at the end of a stay. -/
def flow (β : ℝ) (E : Axes N) (W r : Site → SpinConfiguration N → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x, β * (amplitude E.q η x * height β 0 (amplitude E.p η) y) * W y η +
    magnet β 0 (amplitude E.p η) x * r x η

theorem flow_nonneg (hβ : 0 ≤ β) (hW : ∀ y η, 0 ≤ W y η) (hr : ∀ y η, 0 ≤ r y η) (x : Site)
    (η : SpinConfiguration N) : 0 ≤ flow β E W r x η :=
  add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg hβ (mul_nonneg
    (amplitude_nonneg' _ _ _) (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) y))) (hW y η))
      (mul_nonneg (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x) (hr x η))

theorem measurable_flow (hβ : 0 ≤ β) (E : Axes N) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (x : Site) : Measurable (flow β E W r x) :=
  (Finset.measurable_fun_sum _ fun y _ => (((measurable_height_abs E.q x).mul
    (measurable_height hβ 0 (Local.axisP E) y)).const_mul β).mul (hW y)).add
      ((measurable_magnet' hβ (Local.axisP E) x).mul (hr x))

theorem ofReal_flow (hβ : 0 ≤ β) (hW : ∀ y η, 0 ≤ W y η) (hr : ∀ y η, 0 ≤ r y η) (x : Site)
    (η : SpinConfiguration N) : ENNReal.ofReal (flow β E W r x η) =
      ∑ y ∈ adjacent x, toss β E x y η * ENNReal.ofReal (W y η) +
        ENNReal.ofReal (magnet β 0 (amplitude E.p η) x) * ENNReal.ofReal (r x η) := by
  have h0 (y : Site) : 0 ≤ β * (amplitude E.q η x * height β 0 (amplitude E.p η) y) :=
    mul_nonneg hβ (mul_nonneg (amplitude_nonneg' _ _ _)
      (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) y))
  have hm := magnet_nonneg hβ le_rfl (amplitude_nonneg' E.p η) x
  rw [flow, ENNReal.ofReal_add (Finset.sum_nonneg fun y _ => mul_nonneg (h0 y) (hW y η))
    (mul_nonneg hm (hr x η)), ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (h0 y) (hW y η),
    ENNReal.ofReal_mul hm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (h0 y))

/-- The equation in terms of the flow. -/
theorem magnet_mul_drift (h : η ∈ inner β E) (W r : Site → SpinConfiguration N → ℝ) :
    magnet β 0 (amplitude E.p η) x * drift β E W r x η =
      amplitude E.q η x * pressure β (amplitude E.p η) x * W x η - flow β E W r x η := by
  have hm := (h x).2.2.1.ne'
  have hn := (h x).2.2.2.ne'
  have h1 : ∑ y ∈ adjacent x, rate β E x y η * (W x η - W y η) =
      magnet β 0 (amplitude E.q η) x * (amplitude E.q η x * pressure β (amplitude E.p η) x *
        W x η - ∑ y ∈ adjacent x, β * (amplitude E.q η x * height β 0 (amplitude E.p η) y) *
          W y η) := by
    rw [pressure, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [rate, ite_eq_left hy, height]
    ring
  rw [drift, h1, speed, flow]
  field_simp
  ring

theorem hasDerivAt_shift {g : SpinConfiguration N → ℝ} {D : ℝ}
    (h : HasDerivAt (fun t => g (swirlAt E x t (swirlAt E x θ η))) D 0) :
    HasDerivAt (fun t => g (swirlAt E x t η)) D θ := by
  have h1 : HasDerivAt (fun t => g (swirlAt E x (t - θ) (swirlAt E x θ η))) D θ := by
    have h2 : HasDerivAt (fun t => g (swirlAt E x t (swirlAt E x θ η))) D (θ - θ) := by
      rwa [sub_self]
    exact h2.comp_sub_const θ θ
  simpa only [swirlAt_add, sub_add_cancel] using h1

/-- The mean of the values after one jump and of the loss. -/
theorem act_flow (hβ : 0 ≤ β) (hW : ∀ y, Measurable (W y))
    (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η) (z : State N) :
    act (step hβ E) (fun w => ENNReal.ofReal (W w.1 w.2)) z +
      act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
        ENNReal.ofReal (r w.1 w.2)) z =
      act (hold β E) (fun w => ENNReal.ofReal (flow β E W r w.1 w.2)) z := by
  have hWm : Measurable fun w : State N => ENNReal.ofReal (W w.1 w.2) :=
    measurable_state fun y => (hW y).ennreal_ofReal
  have hm : Measurable fun w : State N =>
      ∑ y ∈ adjacent w.1, toss β E w.1 y w.2 * ENNReal.ofReal (W y w.2) :=
    measurable_state fun x => Finset.measurable_fun_sum (adjacent x) fun y _ =>
      (measurable_toss hβ E x y).mul (hW y).ennreal_ofReal
  rw [act_step hβ E hWm, ← act_add _ hm]
  exact lintegral_congr fun w => (ofReal_flow hβ hW0 hr0 w.1 w.2).symm

theorem measurable_flow_state (hβ : 0 ≤ β) (E : Axes N) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) :
    Measurable fun w : State N => ENNReal.ofReal (flow β E W r w.1 w.2) :=
  measurable_state fun x => (measurable_flow hβ E hW hr x).ennreal_ofReal

theorem act_hold_flow (hβ : 0 ≤ β) (h : η ∈ inner β E) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) :
    act (hold β E) (fun w => ENNReal.ofReal (flow β E W r w.1 w.2)) (x, η) =
      ∫⁻ θ in Ioo 0 (rest E x η),
        ENNReal.ofReal (gain β E x η θ * flow β E W r x (swirlAt E x θ η)) := by
  rw [act_hold_eq hβ h (measurable_flow_state hβ E hW hr)]
  exact lintegral_congr fun θ => (ENNReal.ofReal_mul (gain_pos h).le).symm

/-- The value at the start is paid by one jump and the loss, if the value stays
small against the probability that the stay lasts to the end of the quadrant. -/
theorem Below.le_act_of_tendsto (hβ : 0 < β) (h : Below β E W r x) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η)
    (hη : η ∈ inner β E) (hlim : Tendsto (fun θ => fade β E x η θ * W x (swirlAt E x θ η))
      (𝓝[<] (rest E x η)) (𝓝 0)) :
    ENNReal.ofReal (W x η) ≤ act (step hβ.le E) (fun w => ENNReal.ofReal (W w.1 w.2)) (x, η) +
      act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
        ENNReal.ofReal (r w.1 w.2)) (x, η) := by
  rw [act_flow hβ.le hW hW0 hr0, act_hold_flow hβ.le hη hW hr]
  have hD (θ : ℝ) (hθ : θ ∈ Ico 0 (rest E x η)) := h _ (during hβ hη hθ).1
  choose! D hD1 hD2 using hD
  have h1 := ofReal_le_descent_of_tendsto (S := fade β E x η)
    (f := fun θ => W x (swirlAt E x θ η)) (f' := D)
    (φ := fun θ => gain β E x η θ * flow β E W r x (swirlAt E x θ η))
    (rest_pos hη x) (fun θ hθ => hasDerivAt_fade hβ hη hθ)
    (fun θ hθ => hasDerivAt_shift (hD1 θ hθ))
    ((measurable_gain hβ.le E x η).mul ((measurable_flow hβ.le E hW hr x).comp
      (measurable_along E x η)))
    (fun θ hθ => mul_nonneg (gain_pos hη).le (flow_nonneg hβ.le hW0 hr0 _ _))
    (fun θ hθ => by
      have hi := (during hβ hη hθ).1
      have hg := (gain_pos (θ := θ) (x := x) hη).le
      have h2 := mul_le_mul_of_nonneg_left (hD2 θ hθ)
        (mul_nonneg hg (hi x).2.2.1.le)
      rw [mul_assoc, magnet_mul_drift hi] at h2
      rw [fade_eq hβ hη hθ]
      linarith)
    hlim (fade_zero hη x)
  simpa only [swirlAt_zero] using h1

/-- The value at the start is paid by one jump and the loss. -/
theorem Below.le_act (hβ : 0 < β) (h : Below β E W r x) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η)
    (hB : ∀ η, W x η ≤ B) (hη : η ∈ inner β E) :
    ENNReal.ofReal (W x η) ≤ act (step hβ.le E) (fun w => ENNReal.ofReal (W w.1 w.2)) (x, η) +
      act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
        ENNReal.ofReal (r w.1 w.2)) (x, η) := by
  refine h.le_act_of_tendsto hβ hW hr hW0 hr0 hη ?_
  have h2 := (tendsto_fade hβ.le hη x).mul_const B
  rw [zero_mul] at h2
  have h0 (θ : ℝ) (hθ : θ ∈ Ioo 0 (rest E x η)) : 0 ≤ fade β E x η θ := by
    have hθ' : θ ∈ Ico 0 (rest E x η) := ⟨hθ.1.le, hθ.2⟩
    rw [fade_eq hβ hη hθ']
    exact mul_nonneg (gain_pos hη).le ((during hβ hη hθ').1 x).2.2.1.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsLT (rest_pos hη x)] with θ hθ
  · exact mul_nonneg (h0 θ hθ) (hW0 _ _)
  · exact mul_le_mul_of_nonneg_left (hB _) (h0 θ hθ)

/-- For a solution one jump and the loss are paid by the value at the start. -/
theorem Solves.act_le (hβ : 0 < β) (h : Solves β E W r x) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η)
    (hη : η ∈ inner β E) :
    act (step hβ.le E) (fun w => ENNReal.ofReal (W w.1 w.2)) (x, η) +
      act (hold β E) (fun w => ENNReal.ofReal (magnet β 0 (amplitude E.p w.2) w.1) *
        ENNReal.ofReal (r w.1 w.2)) (x, η) ≤ ENNReal.ofReal (W x η) := by
  rw [act_flow hβ.le hW hW0 hr0, act_hold_flow hβ.le hη hW hr]
  have h1 := descent_le_ofReal (S := fade β E x η) (f := fun θ => W x (swirlAt E x θ η))
    (φ := fun θ => gain β E x η θ * flow β E W r x (swirlAt E x θ η))
    (rest_pos hη x) (fun θ hθ => hasDerivAt_fade hβ hη hθ)
    (fun θ hθ => hasDerivAt_shift (h _ (during hβ hη hθ).1))
    (fun θ hθ => mul_nonneg (gain_pos hη).le (flow_nonneg hβ.le hW0 hr0 _ _))
    (fun θ hθ => by
      rw [fade_eq hβ hη hθ, mul_assoc (gain β E x η θ), magnet_mul_drift (during hβ hη hθ).1]
      ring)
    (fun θ hθ => by
      rw [fade_eq hβ hη hθ]
      exact mul_nonneg (gain_pos hη).le ((during hβ hη hθ).1 x).2.2.1.le)
    (fun θ _ => hW0 _ _) (fade_zero hη x)
  simpa only [swirlAt_zero] using h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
