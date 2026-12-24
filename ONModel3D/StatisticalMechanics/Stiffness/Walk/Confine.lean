module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Boxed
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Value
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The marked mean of a finite box is at most the expected loss of the paths which
stay in the box and use the environment of the infinite volume,
continuity/scalar-variance/potential.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise
open Mark (Axes)
open Directional (adjacent)
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Λ Q B : Finset Site} {g : Site → ℝ} {a : Site → ℝ} {A : Set (State N)}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {F G : State N → ℝ≥0∞}

/-- The marked mean of a box as a function on environments. -/
def confined (β R : ℝ) (E : Axes N) (Λ Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ := boxed β R Λ Q g (amplitude E.p η) x

theorem label_nonneg (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (hg : ∀ x, 0 ≤ g x) (x : Site)
    (η : SpinConfiguration N) : 0 ≤ label β R E Q g x η := by
  refine div_nonneg (mul_nonneg (amplitude_nonneg' _ _ _) ?_) (mul_nonneg (sq_nonneg _)
    (magnet_nonneg hβ le_rfl (amplitude_nonneg' _ _) x))
  split_ifs
  exacts [hg x, le_rfl]

theorem measurable_label (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (label β R E Q g x) :=
  ((measurable_height_abs E.q x).mul_const _).div
    ((measurable_magnet' hβ (Local.axisP E) x).const_mul _)

theorem confined_nonneg (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (hg : ∀ x, 0 ≤ g x) (x : Site)
    (η : SpinConfiguration N) : 0 ≤ confined β R E Λ Q g x η :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (boxKernel_nonneg hβ 0 Λ _ x y) (hg y))
    (mul_nonneg (sq_nonneg _) (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x))

theorem confined_out (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (hx : x ∉ Λ)
    (η : SpinConfiguration N) : confined β R E Λ Q g x η = 0 := by
  rw [confined, boxed, Finset.sum_eq_zero fun y _ => by
    rw [boxKernel_out β 0 _ fun h => hx h.1, zero_mul], zero_div]

theorem measurable_coordinates (v : SpinSpace N) : Measurable fun η : SpinConfiguration N =>
    amplitude v η := Measurable.of_eval fun x => measurable_height_abs v x

theorem measurable_confined (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Λ Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (confined β R E Λ Q g x) := by
  refine (Finset.measurable_fun_sum _ fun y _ => Measurable.mul_const ?_ _).div
    ((measurable_height hβ 0 (Local.axisP E) x).const_mul _)
  have h1 : Measurable fun η : SpinConfiguration N => ((0:ℝ), amplitude E.p η) :=
    measurable_const.prodMk (measurable_coordinates E.p)
  have h2 := (continuous_boxKernel β Λ x y).measurable.comp h1
  exact h2

/-- The marked mean of a box lies below the equation of the paths. -/
theorem below_confined (hβ : 0 ≤ β) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (hx : x ∈ Λ) :
    Below β E (confined β R E Λ Q g) (label β R E Q g) x := by
  intro η h
  have ha : ∀ x, 0 ≤ amplitude E.p η x := amplitude_nonneg' _ _
  have h0 := (inner_amplitude h x).1
  let w (t : ℝ) := ∑ y ∈ Q, boxKernel β 0 Λ (update (amplitude E.p η) x t) x y / t * g y
  have hw0 : w (amplitude E.p η x) =
      (∑ y ∈ Q, boxKernel β 0 Λ (amplitude E.p η) x y * g y) / amplitude E.p η x := by
    simp only [w, update_eq_self, Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hw := HasDerivAt.fun_sum fun y (_ : y ∈ Q) => (hasDerivAt_box (β := β) h0 hx y).mul_const (g y)
  have h1 := hasDerivAt_quotient (Ψ := fun a => boxed β R Λ Q g a x) (w := w)
    (U := boxed β R Λ Q g (amplitude E.p η)) (γ := if x ∈ Q then g x else 0)
    (F := plusBox β 0 (amplitude E.p η) Λ (torque β 0 (amplitude E.p η) x)) hβ h hR
      (fun t ht => ?_) (hw.congr_deriv ?_) ?_
  · refine ⟨_, h1, ?_⟩
    rw [drift, label]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (amplitude_nonneg' _ _ _)
      (confined_nonneg hβ R E hg x η)) (sub_nonneg.mpr (force_le_plusBox hβ le_rfl ha hx)))
  · simp only [boxed, w, height, update_self]
    rw [Finset.sum_congr rfl fun y _ => (by ring :
      boxKernel β 0 Λ (update (amplitude E.p η) x t) x y / t * g y =
        boxKernel β 0 Λ (update (amplitude E.p η) x t) x y * g y / t), ← Finset.sum_div, div_div]
    exact congrArg _ (by ring)
  · have e1 (k : Site) : R ^ 2 * (height β 0 (amplitude E.p η) k *
        boxed β R Λ Q g (amplitude E.p η) k) =
          ∑ y ∈ Q, boxKernel β 0 Λ (amplitude E.p η) k y * g y :=
      (sum_mul_eq hR (height_pos_of_inner h k)).symm
    simp only [e1, hw0]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq]
    refine congrArg₂ (· - ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun y _ => ?_))
      (Finset.sum_congr rfl fun y _ => by ring)
    rw [mul_assoc, Finset.sum_mul]
  · rw [hw0, sum_mul_eq (g := g) (Q := Q) (κ := fun y => boxKernel β 0 Λ (amplitude E.p η) x y) hR
      (height_pos_of_inner h x), height, boxed, height]
    field_simp

/-- At the end of a stay the marked mean of a box is small against the chance of
the stay. -/
theorem tendsto_confined (hβ : 0 < β) (hR : R ≠ 0) (g : Site → ℝ) (h : η ∈ inner β E) (x : Site) :
    Tendsto (fun θ => fade β E x η θ * confined β R E Λ Q g x (swirlAt E x θ η))
      (𝓝[<] (rest E x η)) (𝓝 0) := by
  let w (t : ℝ) := ∑ y ∈ Q, reading β Λ (amplitude E.p η) x y t * g y
  have hw : Continuous w := continuous_finsetSum _ fun y _ =>
    (continuous_reading β Λ _ x y).mul continuous_const
  have hw0 : w 0 = 0 := Finset.sum_eq_zero fun y _ => by rw [reading_zero, zero_mul]
  have hl : Continuous (level E x η) := (continuous_const.mul Real.continuous_cos).sub
    (continuous_const.mul Real.continuous_sin)
  have ht : Continuous (tilt β (amplitude E.p η) x) := continuous_relative β 0 (amplitude E.p η) x
  have hc : Continuous fun θ => gain β E x η θ * (w (level E x η θ) / R ^ 2) :=
    ((ht.comp hl).div_const _).mul ((hw.comp hl).div_const _)
  have h1 : level E x η (rest E x η) = 0 := sub_at_end (inner_amplitude h x).2
  have h2 := (hc.tendsto (rest E x η)).mono_left (nhdsWithin_le_nhds (s := Iio (rest E x η)))
  rw [h1, hw0, zero_div, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (rest_pos h x)] with θ hθ
  have hθ' : θ ∈ Ico 0 (rest E x η) := ⟨hθ.1.le, hθ.2⟩
  obtain ⟨hi, hp, hl0, _⟩ := during hβ h hθ'
  have hm := (hi x).2.2.1.ne'
  have h3 : ∑ y ∈ Q, boxKernel β 0 Λ (amplitude E.p (swirlAt E x θ η)) x y * g y =
      level E x η θ * w (level E x η θ) := by
    rw [hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [boxKernel_reading, mul_assoc]
  have h4 : amplitude E.p (swirlAt E x θ η) x = level E x η θ := by rw [hp, update_self]
  rw [fade_eq hβ h hθ', confined, boxed, h3, height, h4]
  have h5 := hl0.ne'
  field_simp

/-- One step of the paths in the box. -/
theorem confined_le_step (hβ : 0 < β) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) {z : State N}
    (hz : z ∈ within β E) (hA : MeasurableSet {z : State N | z.1 ∈ Λ}) :
    value (confined β R E Λ Q g) z ≤ loss β E (label β R E Q g) z +
      act ((step hβ.le E).restrict hA) (value (confined β R E Λ Q g)) z := by
  by_cases hx : z.1 ∈ Λ
  · have h1 := (below_confined (E := E) (Q := Q) hβ.le hR hg hx).le_act_of_tendsto hβ
      (measurable_confined hβ.le R E Λ Q g) (measurable_label hβ.le R E Q g)
      (confined_nonneg hβ.le R E hg) (label_nonneg hβ.le R E hg) hz
      (tendsto_confined hβ hR g hz z.1)
    have h2 : {z : State N | z.1 ∈ Λ}.indicator (value (confined β R E Λ Q g)) =
        value (confined β R E Λ Q g) := indicator_eq_self.mpr fun w hw => by
      by_contra h3
      exact hw (by rw [value, confined_out β R E Q g h3, ENNReal.ofReal_zero])
    rw [act_restrict, h2, add_comm]
    exact h1
  · rw [value, confined_out β R E Q g hx, ENNReal.ofReal_zero]
    exact zero_le

/-- If the visits have a finite mean, a function which is paid by one step and a
source is almost surely at most the expected sum of the source. -/
theorem Walks.ae_le_green (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hA : MeasurableSet A)
    (hF : Measurable F) (hG : Measurable G) (hstep : ∀ z ∈ within β E,
      G z ≤ F z + act ((step h.nonneg E).restrict hA) G z)
    (hfin : ∫⁻ η, ENNReal.ofReal (speed β E x η) * act (green ((step h.nonneg E).restrict hA)) G
      (x, η) ∂(shade E ν).toMeasure ≠ ∞) :
    ∀ᵐ η ∂(shade E ν).toMeasure,
      G (x, η) ≤ act (green ((step h.nonneg E).restrict hA)) F (x, η) := by
  have hm : Measurable fun η => ENNReal.ofReal (speed β E x η) *
      act (green ((step h.nonneg E).restrict hA)) G (x, η) :=
    (measurable_speed h.nonneg E x).ennreal_ofReal.mul
      (measurable_section (measurable_act _ hG) x)
  filter_upwards [hi, ae_lt_top hm hfin] with η hη hlt
  have hs : ENNReal.ofReal (speed β E x η) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos (hη x).2.2.1 (hη x).2.2.2)).ne'
  have h1 : act (green ((step h.nonneg E).restrict hA)) G (x, η) ≠ ∞ := fun h2 => by
    rw [h2, ENNReal.mul_top hs] at hlt
    exact absurd hlt (lt_irrefl _)
  rw [act_green] at h1
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1
  have h3 := le_partialSum_add hF hG (act_restrict_mono_on h.nonneg hA
    fun z hz w _ hw => next_within hβ hz hw) hstep
  refine ge_of_tendsto' (tendsto_const_nhds.add h2 |>.trans_eq (by rw [add_zero])) fun n => ?_
  exact (h3 n (x, η) hη).trans (add_le_add (sum_iter_le _ _ _ _) le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
