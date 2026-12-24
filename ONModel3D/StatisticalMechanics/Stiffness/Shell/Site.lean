module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Energy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The energy balance of the marked potential at one site. The square at the site
with the rate of the arrivals and the energy of the departures are paid by the
squares at the neighbours and by the source,
continuity/scalar-variance/shell.md (16) before the sum over the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open MeasureTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open Walk (Walks State pot push speed rate inflow act hold inner)
open scoped ENNReal

variable {N : ℕ+} {β R : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Q : Finset Site} {g : Site → ℝ}

theorem measurable_rate (hβ : 0 ≤ β) (E : Axes N) (x y : Site) : Measurable (rate β E x y) := by
  unfold Walk.rate
  split_ifs
  · exact ((measurable_height hβ 0 (Local.axisQ E) x).mul
      (measurable_height hβ 0 (Local.axisP E) y)).const_mul β
  · exact measurable_const

theorem rate_mem (hβ : 0 ≤ β) (E : Axes N) (x y : Site) (η : SpinConfiguration N) :
    rate β E x y η ∈ Set.Icc 0 β := by
  refine ⟨Walk.rate_nonneg hβ E x y η, ?_⟩
  rw [Walk.rate]
  split_ifs
  · have h1 := height_nonneg hβ le_rfl (Walk.amplitude_nonneg' E.p η) y
    exact mul_le_of_le_one_right hβ ((mul_le_of_le_one_left h1 (height_le_one β 0
      (Local.axisQ E) η x)).trans (height_le_one β 0 (Local.axisP E) η y))
  · exact hβ

/-- The potential solves the equation of the paths in the integrated form. -/
theorem pot_eq_act (hβ : 0 < β) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (x : Site) {η : SpinConfiguration N}
    (hη : η ∈ inner β E) : ENNReal.ofReal (pot β R E Q g x η) = act (hold β E)
      (fun w => ENNReal.ofReal (Walk.flow β E (pot β R E Q g) (push β R E Q g) w.1 w.2)) (x, η) := by
  have hW := Walk.measurable_pot hβ.le R E Q g
  have hr := Walk.measurable_push hβ.le R E Q g
  have hW0 := Walk.pot_nonneg (Q := Q) hβ.le hg R E
  have hr0 := Walk.push_nonneg β R E Q g
  have hs := Walk.solves_pot (E := E) (Q := Q) hβ.le hg hR x
  rw [← Walk.act_flow hβ.le hW hW0 hr0 (x, η)]
  exact le_antisymm (hs.below.le_act hβ hW hr hW0 hr0 (Walk.pot_le hβ.le hg R E x) hη)
    (hs.act_le hβ hW hr hW0 hr0 hη)

/-- The part of the right side at one site. -/
def paid (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x, rate β E x y η * pot β R E Q g y η ^ 2 +
    2 * (speed β E x η * push β R E Q g x η * pot β R E Q g x η)

/-- The energy of the departures. -/
def spent (β R : ℝ) (E : Axes N) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ adjacent x, rate β E x y η * (pot β R E Q g x η - pot β R E Q g y η) ^ 2

section Measurable

variable {W r : Site → SpinConfiguration N → ℝ}

theorem measurable_rough (hβ : 0 ≤ β) (hW : ∀ y, Measurable (W y)) :
    Measurable fun w : State N => ENNReal.ofReal (Walk.rough β E 2 W w.1 w.2) := by
  refine Walk.measurable_state fun x => ?_
  have h (y : Site) : Measurable fun η => Walk.leap β E x y η *
      (W x η ^ (2 / 2 : ℝ) - W y η ^ (2 / 2 : ℝ)) ^ 2 :=
    (Walk.measurable_leap hβ E x y).mul
      ((((hW x).pow_const _).sub ((hW y).pow_const _)).pow_const 2)
  exact (Finset.measurable_fun_sum (adjacent x) fun y _ => h y).ennreal_ofReal

theorem measurable_gained (hβ : 0 ≤ β) (hW : ∀ y, Measurable (W y)) (hr : ∀ y, Measurable (r y)) :
    Measurable fun w : State N => ENNReal.ofReal (Walk.gained β E 2 W r w.1 w.2) := by
  refine Walk.measurable_state fun x => ?_
  have h (y : Site) : Measurable fun η => Walk.leap β E x y η * W y η ^ (2:ℝ) :=
    (Walk.measurable_leap hβ E x y).mul ((hW y).pow_const _)
  have h1 : Measurable fun η => 2 * (magnet β 0 (amplitude E.p η) x * r x η *
      W x η ^ (2 - 1 : ℝ)) :=
    (((Walk.measurable_magnet' hβ (Local.axisP E) x).mul (hr x)).mul
      ((hW x).pow_const _)).const_mul 2
  exact ((Finset.measurable_fun_sum (adjacent x) fun y _ => h y).add h1).ennreal_ofReal

/-- The rates with the mean sign of the second colour. -/
theorem magnet_mul_rough (x : Site) (η : SpinConfiguration N) :
    magnet β 0 (amplitude E.q η) x * Walk.rough β E 2 W x η =
      ∑ y ∈ adjacent x, rate β E x y η * (W x η - W y η) ^ 2 := by
  rw [Walk.rough, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← mul_assoc, Walk.magnet_mul_leap β E x y η hy, div_self two_ne_zero, Real.rpow_one,
    Real.rpow_one]

theorem magnet_mul_gained (x : Site) (η : SpinConfiguration N) :
    magnet β 0 (amplitude E.q η) x * Walk.gained β E 2 W r x η =
      ∑ y ∈ adjacent x, rate β E x y η * W y η ^ 2 + 2 * (speed β E x η * r x η * W x η) := by
  rw [Walk.gained, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy => ?_) ?_
  · rw [← mul_assoc, Walk.magnet_mul_leap β E x y η hy, Real.rpow_two]
  · have e : (2 - 1 : ℝ) = 1 := by norm_num
    rw [e, Real.rpow_one, Walk.speed]
    ring

end Measurable

/-- The square at the start of a stay with the weight of the arrivals. -/
theorem stay_le (hβ : 0 < β) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (x : Site) {η : SpinConfiguration N}
    (hη : η ∈ inner β E) : ENNReal.ofReal (inflow β E x η * pot β R E Q g x η ^ 2) +
      ENNReal.ofReal (inflow β E x η) * act (hold β E)
        (fun w => ENNReal.ofReal (Walk.rough β E 2 (pot β R E Q g) w.1 w.2)) (x, η) ≤
      ENNReal.ofReal (inflow β E x η) * act (hold β E)
        (fun w => ENNReal.ofReal (Walk.gained β E 2 (pot β R E Q g) (push β R E Q g) w.1 w.2))
          (x, η) := by
  rw [ENNReal.ofReal_mul (Walk.inflow_nonneg hβ.le E x η), ← mul_add]
  refine mul_le_mul_right ?_ _
  have h2 := Walk.power_stay (p := 2) hβ le_rfl hη (Walk.measurable_pot hβ.le R E Q g)
    (Walk.measurable_push hβ.le R E Q g) (Walk.pot_nonneg (Q := Q) hβ.le hg R E)
    (Walk.push_nonneg β R E Q g) (fun η _ => Walk.pot_le hβ.le hg R E x η)
    fun η hη => pot_eq_act hβ hR hg x hη
  rwa [Real.rpow_two] at h2

theorem lintegral_site (h : Walks β E ν) (hβ : 0 < β)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (x : Site) :
    ∫⁻ η, ENNReal.ofReal (inflow β E x η * pot β R E Q g x η ^ 2) ∂(shade E ν).toMeasure +
        ∫⁻ η, ENNReal.ofReal (spent β R E Q g x η) ∂(shade E ν).toMeasure ≤
      ∫⁻ η, ENNReal.ofReal (paid β R E Q g x η) ∂(shade E ν).toMeasure := by
  have hW := Walk.measurable_pot hβ.le R E Q g
  have hr := Walk.measurable_push hβ.le R E Q g
  have hn0 (η : SpinConfiguration N) := magnet_nonneg hβ.le le_rfl (Walk.amplitude_nonneg' E.q η) x
  have hIm : Measurable fun η => ENNReal.ofReal (inflow β E x η * pot β R E Q g x η ^ 2) :=
    ((Walk.measurable_inflow hβ.le E x).mul ((hW x).pow_const 2)).ennreal_ofReal
  have h1 := lintegral_mono_ae (hi.mono fun η hη => stay_le (Q := Q) hβ hR hg x hη)
  rw [lintegral_add_left hIm, h.hold_eq x (measurable_rough hβ.le hW),
    h.hold_eq x (measurable_gained hβ.le hW hr)] at h1
  simp only [← ENNReal.ofReal_mul (hn0 _), magnet_mul_rough, magnet_mul_gained] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
