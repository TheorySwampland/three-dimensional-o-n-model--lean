module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second moment of the number of sites with a large weight in a finite region,
continuity/strip-tail.md (4). Near pairs use the tail once, distant pairs twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- The number of the sites of Y with a weight above T. -/
def crowd (β : ℝ) (E : Axes N) (n : ℕ) (T : ℝ) (Y : Finset Site) (η : SpinConfiguration N) : ℝ :=
  ∑ y ∈ Y, if T < Span.cost β E n y η then 1 else 0

theorem crowd_mem (β : ℝ) (E : Axes N) (n : ℕ) (T : ℝ) (Y : Finset Site) (η : SpinConfiguration N) :
    crowd β E n T Y η ∈ Set.Icc (0:ℝ) Y.card := by
  refine ⟨Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by simp)
  split_ifs <;> norm_num

theorem measurable_crowd (hm : ∀ i, Measurable (Span.cost β E n i)) (T : ℝ) (Y : Finset Site) :
    Measurable (crowd β E n T Y) :=
  Finset.measurable_fun_sum _ fun y _ => Measurable.ite (measurableSet_lt measurable_const (hm y))
    measurable_const measurable_const

theorem exists_crowd_square (hm : ∀ i, Measurable (Span.cost β E n i)) (ht : Span.HasJointTail β E ν n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T → ∀ b : ℕ, Real.log T ≤ b → ∀ Y : Finset Site,
      ∫ η, crowd β E n T Y η ^ 2 ∂(shade E ν).toMeasure ≤
        C * ((2 * b + 1) ^ 3 * Y.card * T ^ (-(9/5) : ℝ) + (Y.card : ℝ) ^ 2 * T ^ (-(18/5) : ℝ)) := by
  obtain ⟨C₁, h1⟩ := ht 1
  obtain ⟨C₂, h2⟩ := ht 2
  let C := max (max C₁ C₂) 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun T hT b hb Y => ?_⟩
  have hT0 : 0 < T := by linarith
  let A (y : Site) : Set (SpinConfiguration N) := {η | T < Span.cost β E n y η}
  have hA (y) : MeasurableSet (A y) := measurableSet_lt measurable_const (hm y)
  let μ := (shade E ν).toMeasure
  have p1 (y : Site) : μ.real (A y) ≤ C * T ^ (-(9/5) : ℝ) := by
    have h := h1 T hT (fun _ => y) fun j k hjk => absurd (Subsingleton.elim j k) hjk
    have e : {η : SpinConfiguration N | ∀ _ : Fin 1, T < Span.cost β E n y η} = A y := by
      ext η
      simp [A]
    rw [e] at h
    refine h.trans ?_
    rw [show (-(9/5 * ((1:ℕ):ℝ)) : ℝ) = -(9/5) by norm_num]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
  have p2 (y z : Site) (hyz : Real.log T ≤ dist y z) : μ.real (A y ∩ A z) ≤ C * T ^ (-(18/5) : ℝ) := by
    have h := h2 T hT ![y, z] fun j k hjk => by
      fin_cases j <;> fin_cases k <;> simp_all [dist_comm]
    have e : {η : SpinConfiguration N | ∀ j : Fin 2, T < Span.cost β E n (![y, z] j) η} = A y ∩ A z := by
      ext η
      simp [A, Fin.forall_fin_two]
    rw [e] at h
    refine h.trans ?_
    rw [show (-(9/5 * ((2:ℕ):ℝ)) : ℝ) = -(18/5) by norm_num]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
  have e1 (η : SpinConfiguration N) : crowd β E n T Y η ^ 2 =
      ∑ y ∈ Y, ∑ z ∈ Y, (A y ∩ A z).indicator (fun _ => (1:ℝ)) η := by
    rw [crowd, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hy : T < Span.cost β E n y η <;> by_cases hz : T < Span.cost β E n z η <;>
      simp [A, Set.indicator, hy, hz]
  have hi (y z) : Integrable ((A y ∩ A z).indicator fun _ => (1:ℝ)) μ :=
    (integrable_const _).indicator ((hA y).inter (hA z))
  simp only [e1]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => hi y z]
  have e2 (y z) : ∫ η, (A y ∩ A z).indicator (fun _ => (1:ℝ)) η ∂μ = μ.real (A y ∩ A z) := by
    rw [integral_indicator ((hA y).inter (hA z))]
    simp
  simp only [integral_finsetSum _ fun z _ => hi _ z, e2]
  have hrow (y : Site) : ∑ z ∈ Y, μ.real (A y ∩ A z) ≤
      (2 * b + 1) ^ 3 * (C * T ^ (-(9/5) : ℝ)) + Y.card * (C * T ^ (-(18/5) : ℝ)) := by
    have hterm (z) (_ : z ∈ Y) : μ.real (A y ∩ A z) ≤
        (if z ∈ move y (box b) then C * T ^ (-(9/5) : ℝ) else 0) + C * T ^ (-(18/5) : ℝ) := by
      split_ifs with h
      · exact (measureReal_mono Set.inter_subset_left).trans
          ((p1 y).trans (le_add_of_nonneg_right (by positivity)))
      · rw [zero_add]
        refine p2 y z (hb.trans ?_)
        by_contra hn
        refine h (Scalar.mem_cell_iff.mpr ?_)
        rw [dist_comm]
        exact (not_le.mp hn).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
    have h3 : (Y.filter fun z => z ∈ move y (box b)).card ≤ (move y (box b)).card :=
      Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
    rw [show (move y (box b)).card = (box b).card from Finset.card_map _, Pressure.box_card] at h3
    exact_mod_cast h3
  refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => hrow y).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
