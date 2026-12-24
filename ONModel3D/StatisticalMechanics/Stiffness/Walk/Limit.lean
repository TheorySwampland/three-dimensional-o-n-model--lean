module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Energy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The energy of the powers of the marked potential. The expected losses in the boxes
have finite support and increase to the potential, and their energies are bounded
by the source, continuity/scalar-variance/potential.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent adjacent_symm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β p R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Q S : Finset Site} {r : Site → SpinConfiguration N → ℝ} {g : Site → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The expected loss in a box as a real function which vanishes outside the box. -/
def boxedLoss (hβ : 0 ≤ β) (E : Axes N) (r : Site → SpinConfiguration N → ℝ) (n : ℕ) (x : Site)
    (η : SpinConfiguration N) : ℝ := ((above N (box n)).indicator (killed hβ E r n) (x, η)).toReal

theorem boxedLoss_nonneg (hβ : 0 ≤ β) (E : Axes N) (r : Site → SpinConfiguration N → ℝ) (n : ℕ)
    (x : Site) (η : SpinConfiguration N) : 0 ≤ boxedLoss hβ E r n x η := ENNReal.toReal_nonneg

theorem measurable_killed (hβ : 0 ≤ β) (E : Axes N) (hr : ∀ y, Measurable (r y)) (n : ℕ) :
    Measurable (killed hβ E r n) := measurable_act _ (measurable_loss hβ E hr)

theorem measurable_boxedLoss (hβ : 0 ≤ β) (E : Axes N) (hr : ∀ y, Measurable (r y)) (n : ℕ)
    (x : Site) : Measurable (boxedLoss hβ E r n x) :=
  (measurable_section ((measurable_killed hβ E hr n).indicator
    (measurableSet_above (box n))) x).ennreal_toReal

theorem boxedLoss_out (hβ : 0 ≤ β) (E : Axes N) (r : Site → SpinConfiguration N → ℝ) {n : ℕ}
    (hx : x ∉ box n) (η : SpinConfiguration N) : boxedLoss hβ E r n x η = 0 := by
  rw [boxedLoss, indicator_of_notMem (show (x, η) ∉ above N (box n) from hx), ENNReal.toReal_zero]

/-- The total weight of the source of a power of the potential. -/
def fuel (β R : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (Q : Finset Site)
    (g : Site → ℝ) (p : ℝ) : ℝ≥0∞ := ∑' x, ∫⁻ η, ENNReal.ofReal (p * (speed β E x η *
  push β R E Q g x η * pot β R E Q g x η ^ (p - 1))) ∂(shade E ν).toMeasure

theorem measurable_rate (hβ : 0 ≤ β) (E : Axes N) (x y : Site) : Measurable (rate β E x y) := by
  unfold rate
  split_ifs
  · exact ((measurable_height hβ 0 (Local.axisQ E) x).mul
      (measurable_height hβ 0 (Local.axisP E) y)).const_mul β
  · exact measurable_const

section Source

variable (hβ : 0 < β) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
include hβ hR hg

theorem killed_le (n : ℕ) (y : Site) (hη : η ∈ inner β E) :
    killed hβ.le E (push β R E Q g) n (y, η) ≤ ENNReal.ofReal (pot β R E Q g y η) :=
  le_self_add.trans (killed_add_fled_le hβ (fun y => solves_pot hβ.le hg hR y)
    (measurable_pot hβ.le R E Q g) (measurable_push hβ.le R E Q g) (pot_nonneg hβ.le hg R E)
      (push_nonneg β R E Q g) n (z := (y, η)) hη)

theorem ofReal_boxedLoss (n : ℕ) (y : Site) (hη : η ∈ inner β E) :
    ENNReal.ofReal (boxedLoss hβ.le E (push β R E Q g) n y η) =
      (above N (box n)).indicator (killed hβ.le E (push β R E Q g) n) (y, η) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((indicator_le_self _ _ _).trans (killed_le hβ hR hg n y hη)))

theorem boxedLoss_le (n : ℕ) (y : Site) (hη : η ∈ inner β E) :
    boxedLoss hβ.le E (push β R E Q g) n y η ≤ pot β R E Q g y η :=
  (ENNReal.ofReal_le_ofReal_iff (pot_nonneg hβ.le hg R E y η)).mp
    ((ofReal_boxedLoss hβ hR hg n y hη).trans_le
      ((indicator_le_self _ _ _).trans (killed_le hβ hR hg n y hη)))

/-- The expected losses in the boxes satisfy the equation of the paths. -/
theorem boxedLoss_eq (n : ℕ) (hx : x ∈ box n) (hη : η ∈ inner β E) :
    ENNReal.ofReal (boxedLoss hβ.le E (push β R E Q g) n x η) =
      act (Walk.hold β E) (fun w => ENNReal.ofReal
        (flow β E (boxedLoss hβ.le E (push β R E Q g) n) (push β R E Q g) w.1 w.2)) (x, η) := by
  have hs := measurable_push hβ.le R E Q g
  have hW := measurable_boxedLoss hβ.le E hs n
  have hk := (measurable_killed hβ.le E hs n).indicator (measurableSet_above (N := N) (box n))
  rw [ofReal_boxedLoss hβ hR hg n x hη, indicator_of_mem (show (x, η) ∈ above N (box n) from hx),
    killed, act_green_eq _ (measurable_loss hβ.le E hs), act_restrict,
    ← act_flow hβ.le hW (boxedLoss_nonneg hβ.le E _ n) (push_nonneg β R E Q g) (x, η), add_comm]
  refine congrArg (· + _) (le_antisymm ?_ ?_)
  · refine act_step_mono_on hβ.le hk (measurable_value hW) fun w hw => ?_
    exact (ofReal_boxedLoss hβ hR hg n w.1 (next_within hβ (z := (x, η)) hη hw)).ge
  · refine act_step_mono_on hβ.le (measurable_value hW) hk fun w hw => ?_
    exact (ofReal_boxedLoss hβ hR hg n w.1 (next_within hβ (z := (x, η)) hη hw)).le

end Source

/-- The energy of the expected losses in a box. -/
theorem Walks.boxed_energy_le (h : Walks β E ν) (hβ : 0 < β) (hp : 2 ≤ p)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) {n : ℕ}
    (hS : box n ⊆ S) : ∑ x ∈ S, ∫⁻ η, ∑ y ∈ adjacent x, ENNReal.ofReal (rate β E x y η *
        (boxedLoss hβ.le E (push β R E Q g) n x η ^ (p / 2) -
          boxedLoss hβ.le E (push β R E Q g) n y η ^ (p / 2)) ^ 2) ∂(shade E ν).toMeasure ≤
      fuel β R E ν Q g p := by
  have hs := measurable_push hβ.le R E Q g
  refine (h.energy_le (Λ := box n) (r := push β R E Q g) (K := (∑ y ∈ Q, g y) / R ^ 2) hβ hp hS hi
    (measurable_boxedLoss hβ.le E hs n) hs (boxedLoss_nonneg hβ.le E _ n) (push_nonneg β R E Q g)
    (fun y η hη => (boxedLoss_le hβ hR hg n y hη).trans (pot_le hβ.le hg R E y η))
    (fun y hy η => boxedLoss_out hβ.le E _ hy η)
    (fun x hx η hη => boxedLoss_eq hβ hR hg n hx hη)).trans ?_
  refine (Finset.sum_le_sum fun x _ => lintegral_mono_ae ?_).trans (sum_le_tsum _)
  filter_upwards [hi] with η hη
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (boxedLoss_nonneg hβ.le E _ n x η) (boxedLoss_le hβ hR hg n x hη)
      (by linarith)) (mul_nonneg (speed_nonneg hβ.le E x η) (push_nonneg β R E Q g x η)))
        (by linarith))

theorem Walks.tendsto_boxedLoss (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) :
    ∀ᵐ η ∂(shade E ν).toMeasure, ∀ y, Tendsto (fun n =>
      boxedLoss hβ.le E (push β R E Q g) n y η) atTop (𝓝 (pot β R E Q g y η)) := by
  filter_upwards [ae_all_iff.mpr fun y => h.tendsto_killed (Q := Q) hβ hi hR hg y] with η h2 y
  have h4 := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top)).comp (h2 y)
  rw [show (ENNReal.ofReal (pot β R E Q g (y, η).1 (y, η).2)).toReal = pot β R E Q g y η from
    ENNReal.toReal_ofReal (pot_nonneg hβ.le hg R E y η)] at h4
  refine h4.congr' ?_
  filter_upwards [tendsto_box.eventually_ge_atTop {y}] with n hn
  exact congrArg ENNReal.toReal (indicator_of_mem
    (show (y, η) ∈ above N (box n) from hn (Finset.mem_singleton_self y)) _).symm

/-- The energy of the powers of the potential is paid by its source. -/
theorem Walks.pot_energy_le (h : Walks β E ν) (hβ : 0 < β) (hp : 2 ≤ p)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x)
    (S : Finset Site) : ∫⁻ η, ∑ x ∈ S, ∑ y ∈ adjacent x, ENNReal.ofReal (rate β E x y η *
        (pot β R E Q g x η ^ (p / 2) - pot β R E Q g y η ^ (p / 2)) ^ 2) ∂(shade E ν).toMeasure ≤
      fuel β R E ν Q g p := by
  let W (n : ℕ) := boxedLoss hβ.le E (push β R E Q g) n
  have hWm (n : ℕ) (y : Site) : Measurable (W n y) :=
    measurable_boxedLoss hβ.le E (measurable_push hβ.le R E Q g) n y
  let A (n : ℕ) (η : SpinConfiguration N) := ∑ x ∈ S, ∑ y ∈ adjacent x, ENNReal.ofReal
    (rate β E x y η * (W n x η ^ (p / 2) - W n y η ^ (p / 2)) ^ 2)
  have hterm (n : ℕ) (x y : Site) : Measurable fun η => ENNReal.ofReal
      (rate β E x y η * (W n x η ^ (p / 2) - W n y η ^ (p / 2)) ^ 2) :=
    ((measurable_rate hβ.le E x y).mul ((((hWm n x).pow_const _).sub
      ((hWm n y).pow_const _)).pow_const 2)).ennreal_ofReal
  have hAm (n : ℕ) : Measurable (A n) := Finset.measurable_fun_sum _ fun x _ =>
    Finset.measurable_fun_sum _ fun y _ => hterm n x y
  have hle : ∀ᶠ n in atTop, ∫⁻ η, A n η ∂(shade E ν).toMeasure ≤ fuel β R E ν Q g p :=
    .of_forall fun n => by
      refine le_trans (le_of_eq (lintegral_finsetSum _ fun x _ =>
        Finset.measurable_fun_sum _ fun y _ => hterm n x y)) ?_
      exact (Finset.sum_le_sum_of_subset Finset.subset_union_left).trans
        (h.boxed_energy_le hβ hp hi hR hg (S := S ∪ box n) Finset.subset_union_right)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((lintegral_liminf_le hAm).trans
    (liminf_le_of_frequently_le' hle.frequently))
  filter_upwards [h.tendsto_boxedLoss (Q := Q) hβ hi hR hg] with η h3
  have hc : 0 ≤ p / 2 := by linarith
  refine Tendsto.liminf_eq ?_ |>.symm
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ENNReal.tendsto_ofReal
    (tendsto_const_nhds.mul ((((h3 x).rpow_const (.inr hc)).sub
      ((h3 y).rpow_const (.inr hc))).pow 2))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
