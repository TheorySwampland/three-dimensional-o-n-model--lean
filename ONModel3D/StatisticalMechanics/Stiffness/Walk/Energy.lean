module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Dissipate
public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The energy of the powers of a solution in a finite set which vanishes outside. The
arrivals do not weigh more than the departures, so the energy is paid by the source
alone, continuity/scalar-variance/potential.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent adjacent_symm)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β K p : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Λ S : Finset Site} {W r : Site → SpinConfiguration N → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The rate of the jumps from x to y with the mean sign of the second colour. -/
theorem magnet_mul_leap (β : ℝ) (E : Axes N) (x y : Site) (η : SpinConfiguration N)
    (hy : y ∈ adjacent x) :
    magnet β 0 (amplitude E.q η) x * leap β E x y η = rate β E x y η := by
  rw [leap, rate, ite_eq_left hy, height, height]
  ring

/-- The arrivals and departures of one stay without a clock. -/
theorem Walks.hold_eq (h : Walks β E ν) (x : Site) {F : State N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η, ENNReal.ofReal (inflow β E x η) * act (Walk.hold β E) F (x, η) ∂(shade E ν).toMeasure =
      ∫⁻ η, ENNReal.ofReal (magnet β 0 (amplitude E.q η) x) * F (x, η) ∂(shade E ν).toMeasure := by
  have h1 := h.hold (B := {x}) (α := 0) le_rfl (Finset.mem_singleton_self x) hF
  simpa only [ENNReal.ofReal_zero, zero_mul, zero_add, clock, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, one_mul] using h1

/-- The energy of a family which solves the equation of the paths in a finite set
and vanishes outside. The jumps into the set from outside are included. -/
theorem Walks.energy_le (h : Walks β E ν) (hβ : 0 < β) (hp : 2 ≤ p) (hS : Λ ⊆ S)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hW : ∀ y, Measurable (W y))
    (hr : ∀ y, Measurable (r y)) (hW0 : ∀ y η, 0 ≤ W y η) (hr0 : ∀ y η, 0 ≤ r y η)
    (hK : ∀ y, ∀ η ∈ inner β E, W y η ≤ K) (hout : ∀ y ∉ Λ, ∀ η, W y η = 0)
    (heq : ∀ x ∈ Λ, ∀ η ∈ inner β E, ENNReal.ofReal (W x η) =
      act (Walk.hold β E) (fun w => ENNReal.ofReal (flow β E W r w.1 w.2)) (x, η)) :
    ∑ x ∈ S, ∫⁻ η, ∑ y ∈ adjacent x, ENNReal.ofReal (rate β E x y η *
        (W x η ^ (p / 2) - W y η ^ (p / 2)) ^ 2) ∂(shade E ν).toMeasure ≤
      ∑ x ∈ Λ, ∫⁻ η, ENNReal.ofReal (p * (speed β E x η * r x η * W x η ^ (p - 1)))
        ∂(shade E ν).toMeasure := by
  have hp0 : 0 < p := by linarith
  have hroughm (x : Site) : Measurable (rough β E p W x) :=
    Finset.measurable_fun_sum _ fun y _ => (measurable_leap hβ.le E x y).mul
      ((((hW x).pow_const _).sub ((hW y).pow_const _)).pow_const 2)
  have hgainedm (x : Site) : Measurable (gained β E p W r x) :=
    (Finset.measurable_fun_sum _ fun y _ => (measurable_leap hβ.le E x y).mul
      ((hW y).pow_const _)).add ((((measurable_magnet' hβ.le (Local.axisP E) x).mul (hr x)).mul
        ((hW x).pow_const _)).const_mul p)
  have hRm : Measurable fun w : State N => ENNReal.ofReal (rough β E p W w.1 w.2) :=
    measurable_state fun x => (hroughm x).ennreal_ofReal
  have hGm : Measurable fun w : State N => ENNReal.ofReal (gained β E p W r w.1 w.2) :=
    measurable_state fun x => (hgainedm x).ennreal_ofReal
  have hn0 (x : Site) (η : SpinConfiguration N) := magnet_nonneg hβ.le le_rfl
    (amplitude_nonneg' E.q η) x
  have hrt (x y : Site) (η : SpinConfiguration N) := rate_nonneg hβ.le E x y η
  let P (y : Site) (η : SpinConfiguration N) := ENNReal.ofReal (W y η ^ p)
  have hPm (y : Site) : Measurable (P y) := ((hW y).pow_const p).ennreal_ofReal
  let I (x : Site) := ∫⁻ η, ENNReal.ofReal (inflow β E x η) * P x η ∂(shade E ν).toMeasure
  let J (x y : Site) := ∫⁻ η, ENNReal.ofReal (rate β E x y η) * P y η ∂(shade E ν).toMeasure
  have hratem (x y : Site) : Measurable (rate β E x y) := by
    unfold rate
    split_ifs
    · exact ((measurable_height hβ.le 0 (Local.axisQ E) x).mul
        (measurable_height hβ.le 0 (Local.axisP E) y)).const_mul β
    · exact measurable_const
  have hinm := measurable_inflow hβ.le E
  have hsite (x : Site) (hx : x ∈ Λ) : I x + ∫⁻ η, ∑ y ∈ adjacent x, ENNReal.ofReal
      (rate β E x y η * (W x η ^ (p / 2) - W y η ^ (p / 2)) ^ 2) ∂(shade E ν).toMeasure ≤
        ∑ y ∈ adjacent x, J x y + ∫⁻ η, ENNReal.ofReal (p * (speed β E x η * r x η *
          W x η ^ (p - 1))) ∂(shade E ν).toMeasure := by
    have h1 : I x + ∫⁻ η, ENNReal.ofReal (inflow β E x η) * act (Walk.hold β E)
        (fun w => ENNReal.ofReal (rough β E p W w.1 w.2)) (x, η) ∂(shade E ν).toMeasure ≤
          ∫⁻ η, ENNReal.ofReal (inflow β E x η) * act (Walk.hold β E)
            (fun w => ENNReal.ofReal (gained β E p W r w.1 w.2)) (x, η) ∂(shade E ν).toMeasure := by
      have hIm : Measurable fun η => ENNReal.ofReal (inflow β E x η) * P x η :=
        (hinm x).ennreal_ofReal.mul (hPm x)
      refine (le_of_eq (lintegral_add_left hIm _).symm).trans (lintegral_mono_ae ?_)
      filter_upwards [hi] with η hη
      rw [← mul_add]
      exact mul_le_mul_right (power_stay hβ hp hη hW hr hW0 hr0 (hK x) (heq x hx)) _
    rw [h.hold_eq x hRm, h.hold_eq x hGm] at h1
    refine (le_of_eq (congrArg (I x + ·) (lintegral_congr fun η => ?_))).trans
      (h1.trans (le_of_eq ?_))
    · rw [← ENNReal.ofReal_mul (hn0 x η), ← ENNReal.ofReal_sum_of_nonneg fun y _ =>
        mul_nonneg (hrt x y η) (sq_nonneg _), rough, Finset.mul_sum]
      refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun y hy => ?_)
      rw [← mul_assoc, magnet_mul_leap β E x y η hy]
    · have h2 (y : Site) : Measurable fun η => ENNReal.ofReal (rate β E x y η) * P y η :=
        (hratem x y).ennreal_ofReal.mul (hPm y)
      rw [← lintegral_finsetSum _ fun y _ => h2 y,
        ← lintegral_add_left (Finset.measurable_fun_sum _ fun y _ => h2 y)]
      refine lintegral_congr fun η => ?_
      have h3 (y : Site) : 0 ≤ rate β E x y η * W y η ^ p :=
        mul_nonneg (hrt x y η) (Real.rpow_nonneg (hW0 y η) p)
      have h4 : 0 ≤ p * (speed β E x η * r x η * W x η ^ (p - 1)) := mul_nonneg hp0.le (mul_nonneg
        (mul_nonneg (speed_nonneg hβ.le E x η) (hr0 x η)) (Real.rpow_nonneg (hW0 x η) _))
      have h5 : ∑ y ∈ adjacent x, ENNReal.ofReal (rate β E x y η) * P y η =
          ENNReal.ofReal (∑ y ∈ adjacent x, rate β E x y η * W y η ^ p) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h3 y]
        exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (hrt x y η)).symm
      rw [h5, ← ENNReal.ofReal_mul (hn0 x η), ← ENNReal.ofReal_add (Finset.sum_nonneg fun y _ => h3 y)
        h4, gained, mul_add, Finset.mul_sum]
      refine congrArg ENNReal.ofReal (congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy => ?_) ?_)
      · rw [← mul_assoc, magnet_mul_leap β E x y η hy]
      · rw [speed]
        ring
  have hflow : ∑ x ∈ S, ∑ y ∈ adjacent x, J x y ≤ ∑ x ∈ Λ, I x := by
    have h0 (x y : Site) (hy : y ∉ Λ) : J x y = 0 := by
      have h1 (η : SpinConfiguration N) : P y η = 0 := by
        simp only [P, hout y hy, Real.zero_rpow hp0.ne', ENNReal.ofReal_zero]
      simp only [J, h1, mul_zero, lintegral_zero]
    have h1 (x : Site) : ∑ y ∈ adjacent x, J x y = ∑ y ∈ adjacent x with y ∈ Λ, J x y := by
      refine (Finset.sum_filter_of_ne fun y _ hy => ?_).symm
      by_contra hn
      exact hy (h0 x y hn)
    simp only [h1]
    rw [Finset.sum_comm' (t' := Λ) (s' := fun y => (adjacent y).filter (· ∈ S)) (by
      intro x y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨adjacent_symm h.2.1, h.1⟩, h.2.2⟩,
        fun h => ⟨h.1.2, adjacent_symm h.1.1, h.2⟩⟩)]
    refine Finset.sum_le_sum fun y _ => ?_
    refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
    have hJm (x : Site) : Measurable fun η => ENNReal.ofReal (rate β E x y η) * P y η :=
      (hratem x y).ennreal_ofReal.mul (hPm y)
    refine (le_of_eq (lintegral_finsetSum _ fun x _ => hJm x).symm).trans
      (le_of_eq (lintegral_congr fun η => ?_))
    rw [← Finset.sum_mul, ofReal_inflow hβ.le]
    refine congrArg (· * _) (Finset.sum_congr rfl fun x hx => ?_)
    rw [rate, ite_eq_left (adjacent_symm hx)]
  have hfin : ∑ x ∈ Λ, I x ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun x _ => ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top : ENNReal.ofReal (6 * β * K ^ p) ≠ ∞) ?_
    refine (lintegral_mono_ae ?_).trans_eq ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
    filter_upwards [hi] with η hη
    rw [← ENNReal.ofReal_mul (inflow_nonneg hβ.le E x η)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (inflow_le hβ.le E x η)
      (Real.rpow_le_rpow (hW0 x η) (hK x η hη) hp0.le) (Real.rpow_nonneg (hW0 x η) p) (by positivity))
  have hrest (x : Site) (hx : x ∉ Λ) : ∫⁻ η, ∑ y ∈ adjacent x, ENNReal.ofReal
      (rate β E x y η * (W x η ^ (p / 2) - W y η ^ (p / 2)) ^ 2) ∂(shade E ν).toMeasure =
        ∑ y ∈ adjacent x, J x y := by
    have hJm (y : Site) : Measurable fun η => ENNReal.ofReal (rate β E x y η) * P y η :=
      (hratem x y).ennreal_ofReal.mul (hPm y)
    refine Eq.trans (lintegral_congr fun η => ?_) (lintegral_finsetSum _ fun y _ => hJm y)
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : (W y η ^ (p / 2)) ^ 2 = W y η ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hW0 y η)]
      norm_num
    rw [hout x hx, Real.zero_rpow (by linarith : p / 2 ≠ 0), zero_sub, neg_sq, h1,
      ENNReal.ofReal_mul (hrt x y η)]
  refine (ENNReal.add_le_add_iff_left hfin).mp ?_
  rw [← Finset.sum_sdiff hS, Finset.sum_congr rfl fun x hx => hrest x (Finset.mem_sdiff.mp hx).2,
    add_left_comm, ← Finset.sum_add_distrib]
  refine (add_le_add le_rfl (Finset.sum_le_sum hsite)).trans ?_
  rw [Finset.sum_add_distrib, ← add_assoc, Finset.sum_sdiff hS]
  exact add_le_add hflow le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
