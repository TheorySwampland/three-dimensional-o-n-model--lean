module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Exhaust
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The marked potential of a nonnegative source is the limit of the expected losses
of the paths in growing boxes, for almost every environment,
continuity/scalar-variance/potential.md section 5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Λ Q B : Finset Site} {g : Site → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The marked potential of the first colour as a function on environments. -/
def pot (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ := potential β 0 (amplitude E.p η) R Q g x

/-- The marked mean as a function on environments. -/
def total (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ := whole β R Q g (amplitude E.p η) x

/-- The source of the marked potential. At inner environments it is nonnegative. -/
def push (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ := max (source β 0 E R Q g x η) 0

theorem measurable_pot (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (pot β R E Q g x) :=
  measurable_potential hβ le_rfl (Local.axisP E) R Q g x

theorem measurable_push (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (push β R E Q g x) :=
  (((measurable_height_abs E.q x).mul (measurable_pull hβ 0 (Local.axisP E) Q g x)).div_const
    _).max measurable_const

theorem measurable_total (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable (total β R E Q g x) :=
  (Finset.measurable_fun_sum _ fun y _ => (measurable_kernel hβ le_rfl
    (fun η x => amplitude_nonneg' E.p η x) (measurable_coordinates E.p) x y).mul_const _).div
      ((measurable_height hβ 0 (Local.axisP E) x).const_mul _)

theorem push_nonneg (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : 0 ≤ push β R E Q g x η := le_max_right _ _

section Nonneg

variable (hβ : 0 ≤ β) (hg : ∀ x, 0 ≤ g x)
include hβ hg

theorem total_nonneg (R : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    0 ≤ total β R E Q g x η :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (kernel_nonneg hβ le_rfl
    (amplitude_nonneg' _ _) x y) (hg y)) (mul_nonneg (sq_nonneg _)
      (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x))

theorem pot_nonneg (R : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    0 ≤ pot β R E Q g x η :=
  potential_nonneg hβ le_rfl (amplitude_nonneg' _ _) (fun y _ => hg y) R x

theorem pot_le (R : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    pot β R E Q g x η ≤ (∑ y ∈ Q, g y) / R ^ 2 := by
  refine (potential_le hβ le_rfl (amplitude_nonneg' _ _) (fun y _ => hg y) R x).trans ?_
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (sq_nonneg R)
  exact mul_le_of_le_one_left (hg y) (height_le_one β 0 (Local.axisP E) η y)

/-- The covariance only lowers the marked mean. -/
theorem pot_le_total (R : ℝ) (E : Axes N) (x : Site) (η : SpinConfiguration N) :
    pot β R E Q g x η ≤ total β R E Q g x η := by
  have ha := amplitude_nonneg' E.p η
  rw [pot, potential_eq, total, whole]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_
    (hg y)) (mul_nonneg (sq_nonneg _) (height_nonneg hβ le_rfl ha x))
  exact sub_le_self _ (mul_nonneg (mul_nonneg (ha x) (ha y)) (covariance_nonneg hβ le_rfl ha x y))

theorem push_eq (R : ℝ) (Q : Finset Site) (h : η ∈ inner β E) (x : Site) :
    push β R E Q g x η = source β 0 E R Q g x η := by
  have ha := amplitude_nonneg' E.p η
  refine max_eq_left (div_nonneg (mul_nonneg (amplitude_nonneg' _ _ _) (add_nonneg ?_
    (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hg y) (ha y))
      (response_nonneg hβ le_rfl ha (inner_amplitude h x).1 y)))) (sq_nonneg _))
  split_ifs
  · exact mul_nonneg (hg x) (magnet_nonneg hβ le_rfl ha x)
  · exact le_rfl

/-- The potential solves the equation of the paths. -/
theorem solves_pot (hR : R ≠ 0) (x : Site) :
    Solves β E (pot β R E Q g) (push β R E Q g) x := by
  intro η h
  have h1 := hasDerivAt_potential_angle hβ le_rfl (h x).1 (h x).2.1 (h x).2.2.1 (h x).2.2.2 hR Q g
  refine h1.congr_deriv ?_
  rw [drift, push_eq hβ hg R Q h x, zero_mul, zero_mul, zero_add]
  refine congrArg (fun a => a / _ - _) (Finset.sum_congr rfl fun y hy => ?_)
  rw [rate, ite_eq_left hy]
  rfl

end Nonneg

theorem fled_mono (hβ : 0 < β) {F G : State N → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ w ∈ within β E, F w ≤ G w) (n : ℕ) {z : State N} (hz : z ∈ within β E) :
    fled hβ.le E F n z ≤ fled hβ.le E G n z := by
  have hA := (measurableSet_above (N := N) (box n)).compl
  refine green_mono_within hβ _ (measurable_act _ (hF.indicator hA))
    (measurable_act _ (hG.indicator hA)) (fun w hw => ?_) hz
  refine act_step_mono_on hβ.le (hF.indicator hA) (hG.indicator hA) fun v hv => ?_
  by_cases h1 : v ∈ (above N (box n))ᶜ
  · rw [indicator_of_mem h1, indicator_of_mem h1]
    exact h v (next_within hβ hw hv)
  · rw [indicator_of_notMem h1, indicator_of_notMem h1]

/-- The potential is paid by the loss in a box and the values at the exits. -/
theorem Walks.pot_le_killed (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) {n : ℕ}
    (hx : x ∈ box n) : ∀ᵐ η ∂(shade E ν).toMeasure, value (pot β R E Q g) (x, η) ≤
      killed h.nonneg E (push β R E Q g) n (x, η) +
        fled h.nonneg E (value (total β R E Q g)) n (x, η) := by
  have hA := measurableSet_above (N := N) (box n)
  have hV := measurable_value (measurable_pot h.nonneg R E Q g)
  have hT := measurable_value (measurable_total h.nonneg R E Q g)
  have hl := measurable_loss h.nonneg E (measurable_push h.nonneg R E Q g)
  have hf := measurable_act (step h.nonneg E) (hV.indicator hA.compl)
  have h1 := h.ae_le_green (x := x) hβ hi hA (measurable_plus hl hf) (hV.indicator hA)
    (fun z hz => ?_) (finite_visits h hA (fun z hz => hz) hx (hV.indicator hA)
      (ENNReal.ofReal_ne_top (r := (∑ y ∈ Q, g y) / R ^ 2)) fun z =>
        (indicator_le_self _ _ _).trans (ENNReal.ofReal_le_ofReal (pot_le h.nonneg hg R E _ _)))
  · filter_upwards [h1, hi] with η h2 hη
    rw [indicator_of_mem (show (x, η) ∈ above N (box n) from hx), act_add _ hl] at h2
    exact h2.trans (add_le_add le_rfl (fled_mono hβ hV hT
      (fun w _ => ENNReal.ofReal_le_ofReal (pot_le_total h.nonneg hg R E _ _)) n hη))
  · by_cases ha : z ∈ above N (box n)
    · have h2 := (solves_pot (E := E) (Q := Q) h.nonneg hg hR z.1).below.le_act hβ
        (measurable_pot h.nonneg R E Q g) (measurable_push h.nonneg R E Q g)
        (pot_nonneg h.nonneg hg R E) (push_nonneg β R E Q g) (pot_le h.nonneg hg R E z.1) hz
      have h3 : act (step h.nonneg E) (value (pot β R E Q g)) z =
          act (step h.nonneg E) ((above N (box n)).indicator (value (pot β R E Q g))) z +
            act (step h.nonneg E) ((above N (box n))ᶜ.indicator (value (pot β R E Q g))) z := by
        rw [← act_add _ (hV.indicator hA)]
        exact lintegral_congr fun w => (congrFun (indicator_self_add_compl _ (value _)) w).symm
      rw [indicator_of_mem ha, act_restrict, indicator_indicator, inter_self]
      refine h2.trans (le_of_eq ?_)
      change act (step h.nonneg E) (value (pot β R E Q g)) z + loss β E (push β R E Q g) z = _
      rw [h3]
      ring
    · rw [indicator_of_notMem ha]
      exact zero_le

theorem tendsto_confined_box (hβ : 0 ≤ β) (R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) (η : SpinConfiguration N) :
    Tendsto (fun n => confined β R E (box n) Q g x η) atTop (𝓝 (total β R E Q g x η)) :=
  (tendsto_finsetSum _ fun y _ => ((tendsto_boxKernel hβ le_rfl (amplitude_nonneg' _ _)
    x y).comp tendsto_box).mul_const _).div_const _

/-- No path is lost at infinity. -/
theorem Walks.ae_pot_le (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (x : Site) : ∀ᵐ η ∂(shade E ν).toMeasure, value (pot β R E Q g) (x, η) ≤
      ⨆ n, killed h.nonneg E (push β R E Q g) n (x, η) := by
  obtain ⟨n₀, hn₀⟩ := (tendsto_box.eventually_ge_atTop {x}).exists_forall_of_atTop
  have hx (n : ℕ) (hn : n₀ ≤ n) : x ∈ box n := hn₀ n hn (Finset.mem_singleton_self x)
  have h1 : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ n, n₀ ≤ n → value (confined β R E (box n) Q g) (x, η) ≤
      killed h.nonneg E (label β R E Q g) n (x, η) := ae_all_iff.mpr fun n => by
    by_cases hn : n₀ ≤ n
    · filter_upwards [h.ae_le_green (x := x) hβ hi (measurableSet_above (box n))
        (measurable_loss h.nonneg E (measurable_label h.nonneg R E Q g))
        (measurable_value (measurable_confined h.nonneg R E (box n) Q g))
        (fun z hz => confined_le_step hβ hR hg hz _) (h.finite_confined R hg (hx n hn))]
        with η h2 _
      exact h2
    · exact .of_forall fun _ h2 => absurd h2 hn
  have h2 : ∀ᵐ η ∂(shade E ν).toMeasure, ∀ n, n₀ ≤ n → value (pot β R E Q g) (x, η) ≤
      killed h.nonneg E (push β R E Q g) n (x, η) +
        fled h.nonneg E (value (total β R E Q g)) n (x, η) := ae_all_iff.mpr fun n => by
    by_cases hn : n₀ ≤ n
    · filter_upwards [h.pot_le_killed hβ hi hR hg (hx n hn)] with η h2 _
      exact h2
    · exact .of_forall fun _ h2 => absurd h2 hn
  filter_upwards [h1, h2, hi] with η h3 h4 hη
  let p (n : ℕ) := killed h.nonneg E (label β R E Q g) n (x, η)
  let V := value (total β R E Q g) (x, η)
  have hV : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hp : Monotone p := killed_mono h.nonneg E (measurable_label h.nonneg R E Q g) _
  have h5 (n : ℕ) : p n + fled h.nonneg E (value (total β R E Q g)) n (x, η) ≤ V :=
    killed_add_fled_le hβ (fun y => solves_whole h.nonneg hR Q g y)
      (measurable_total h.nonneg R E Q g) (measurable_label h.nonneg R E Q g)
      (total_nonneg h.nonneg hg R E) (label_nonneg h.nonneg R E hg) n hη
  have h6 : V ≤ ⨆ n, p n := by
    refine le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_confined_box h.nonneg R E Q g x η)) ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    exact (h3 n hn).trans (le_iSup p n)
  have h7 : Tendsto (fun n => V - p n) atTop (𝓝 0) := by
    have h8 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := V)) (tendsto_atTop_iSup hp) (.inl hV)
    rwa [tsub_eq_zero_of_le h6] at h8
  refine ge_of_tendsto (tendsto_const_nhds.add h7 |>.trans_eq (by rw [add_zero])) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  refine (h4 n hn).trans (add_le_add (le_iSup (fun n => killed h.nonneg E (push β R E Q g) n
    (x, η)) n) ?_)
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hV (le_self_add.trans (h5 n))) (h5 n)

/-- The expected losses in the boxes increase to the potential. -/
theorem Walks.tendsto_killed (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (x : Site) : ∀ᵐ η ∂(shade E ν).toMeasure,
      Tendsto (fun n => killed h.nonneg E (push β R E Q g) n (x, η)) atTop
        (𝓝 (value (pot β R E Q g) (x, η))) := by
  filter_upwards [h.ae_pot_le hβ hi hR hg x, hi] with η h1 hη
  have h2 (n : ℕ) : killed h.nonneg E (push β R E Q g) n (x, η) ≤ value (pot β R E Q g) (x, η) :=
    le_self_add.trans (killed_add_fled_le hβ (fun y => solves_pot h.nonneg hg hR y)
      (measurable_pot h.nonneg R E Q g) (measurable_push h.nonneg R E Q g)
      (pot_nonneg h.nonneg hg R E) (push_nonneg β R E Q g) n hη)
  have h3 := tendsto_atTop_iSup (killed_mono h.nonneg E (measurable_push h.nonneg R E Q g) (x, η))
  rwa [le_antisymm (iSup_le h2) h1] at h3
end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
