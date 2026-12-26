module

public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Bound
public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Cube

/-! A uniform finite-time estimate on a simultaneous sequence of cubic
prisms, by the two-step transfer trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle

open MeasureTheory FixedCenter.Large.Charge
open LeeYang (prior)
open Stiffness.Slab (Plate fieldPotential)
open Pressure (sectionLog)

/-- The two-step cycle is an average over two independent columns. -/
theorem two_cycle_le {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {K : C(Y × Y, ℂ)} (hk : Hermitian K)
    {C : ℝ} (h : ∀ x y, ‖K (x,y)‖ ≤ Real.exp C) :
    cycle μ K 0 ≤ Real.exp (2 * C) := by
  have hi {F : Y → ℝ} (hc : Continuous F) (hh : ∀ x, F x ≤ Real.exp (2*C)) :
      ∫ x, F x ∂μ ≤ Real.exp (2*C) :=
    (integral_mono (integrable_of_continuous μ hc) (integrable_const _) hh).trans_eq
      (by simp)
  refine hi (continuous_column_moment hk 0) fun y => ?_
  rw [moment_zero]
  refine hi ((column K y).continuous.norm.pow 2) fun x => ?_
  rw [two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x y) _

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem log_two_cycle_le (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] :
    Real.log (cycle (prior (Plate M) N) (layerKernel β (fun _ => (plane hij).turn) (fun _ => t)
      (fieldPotential β i h M)) 0) ≤ 2 * (cap β h t * (M:ℝ)^2) := by
  exact (Real.log_le_log (cycle_pos hβ _ _ _ 0)
    (two_cycle_le (layerKernel_hermitian hβ _ _) (norm_kernel_le hβ hij h t))).trans_eq
    (Real.log_exp _)

/-- The normalized diagonal pressure lies between the infinite-time section
pressure and a convex combination with a two-step bound. -/
theorem diagonal_estimate (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (n : ℕ) :
    let M := n + 3
    let p := sectionLog β hij h t M
    let a := Real.log (Prism.fieldPartition β i j h t n n).re /
      (Fintype.card (Prism n n) : ℝ)
    p ≤ a ∧ a ≤ (1 - 2 / (M:ℝ)) * p + 2 * cap β h t / M := by
  let T := fun _ : Plate (n+3) => (plane hij).turn
  let A := fieldPotential β i h (n+3)
  let u := fun _ : Plate (n+3) => t
  have hl := log_cycle_ge hβ T u A (n+1)
  have hu := (log_cycle_le hβ T u A (n+1)).trans
    (add_le_add le_rfl (log_two_cycle_le hβ hij h t (n+3)))
  dsimp only
  rw [Prism.field_cycle hβ hij, Complex.ofReal_re, Prism.volume, sectionLog]
  have hm : (((n+1 : ℕ) : ℝ) + 2) = ((n+3 : ℕ) : ℝ) := by push_cast; ring
  rw [hm] at hl ⊢
  have hn : ((n+1 : ℕ) : ℝ) = ((n+3 : ℕ) : ℝ) - 2 := by push_cast; ring
  rw [hn] at hu
  have hp : 0 < ((n+3 : ℕ) : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hl
    field_simp
    rfl
  · rw [div_le_iff₀ (by positivity)]
    refine hu.trans_eq ?_
    field_simp
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Cycle
end
