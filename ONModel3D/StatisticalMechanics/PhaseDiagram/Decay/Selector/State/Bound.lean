module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Bound
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A bound at arbitrary placements, including touching cells, suffices to extract a
common limit for all the permutation masses. Here the dependence on the number of marks
does not matter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State

open Finset MeasureTheory Filter
open Fat
open Mark (Converges Masses)
open Duration (tables doubleWindow density cellMass orderedMass)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j m : Fin N} {n : ℕ} {V : Type} [Fintype V]

/-- First the torus limit, then the lattice limit. -/
def lattice : Filter (ℕ × ℕ) := atTop.curry atTop

theorem lattice_iff {p : ℕ × ℕ → Prop} : (∀ᶠ a in lattice, p a) ↔
    ∀ᶠ R in atTop, ∀ᶠ k in atTop, p (R, k) := Iff.rfl

theorem lattice_radius : Tendsto Prod.fst lattice atTop := tendsto_fst.mono_left curry_le_prod

theorem total_density (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (L : ℕ) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ v, σ v ≠ v) : ∃ C : ℝ, ∀ᶠ R in atTop,
      ∑ x ∈ tables L R (Fin n), (1 / (R : ℝ) ^ 3) ^ n * density h i j R x σ ≤ C := by
  obtain ⟨f, _, ha, _, _, hp⟩ := Duration.fixed_directions hij hm hjm n
  obtain ⟨C, hc, hC⟩ := Duration.density_le_fixed h hij ha hp σ hσ
  obtain ⟨B, _, hB⟩ := Duration.doubleWindow_product (Chain.moment h hij hf) L n
  refine ⟨C * (B + 1), ?_⟩
  filter_upwards [hB] with R hR
  let w : Fin n → Site → ℝ := fun _ _ => 1
  let F := fun s => ∏ l, doubleWindow i j ν L R (f l) (w l) s
  have hcF : Continuous F := continuous_finsetProd _ fun _ _ =>
    Duration.continuous_doubleWindow _ _ _ _ _ _ _
  have h1 : (∫ s, F s ∂ν.toMeasure).re ≤ B + 1 := by
    have h2 := Duration.integral_product_cap (μ := ν.toMeasure) hcF (continuous_const (y := (1 : ℂ)))
      (one_pos (α := ℝ))
    have h3 : ∫ s, ‖F s‖ ^ 2 ∂ν.toMeasure ≤ B := hR f w univ ha (fun _ _ => by norm_num [w])
    simpa using h2.trans (by simpa using add_le_add_left h3 (1 : ℝ) : _ ≤ B + 1)
  unfold F at h1
  rw [Duration.window_product_eq] at h1
  simp only [w, prod_const_one, one_mul] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hc.le)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC R x) (by positivity)

theorem bounded (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hf : Chain.IsFree i j ν) (D g : ℕ) (e : V ≃ Fin (Fintype.card V))
    (z : V → Cell) {σ : Equiv.Perm V} (hσ : ∀ v, σ v ≠ v) :
    ∃ C : ℝ, ∀ᶠ a in lattice, cellMass h i j D a.1 a.2 g V e z σ ∈ Set.Icc 0 C := by
  let L := 4 * D + 1
  let n := Fintype.card V
  obtain ⟨C, hC⟩ := total_density h hij hm hjm hf L (Duration.permCongr_ne e hσ)
  refine ⟨C + 1, lattice_iff.mpr ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with R hR hR1
  have hw : ∀ x ∈ tables L R (Fin n), 0 ≤ (1 / (R : ℝ) ^ 3) ^ n ∧ (1 / (R : ℝ) ^ 3) ^ n ≤ 1 := by
    intro x _
    refine ⟨by positivity, pow_le_one₀ (by positivity) ?_⟩
    rw [one_div]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hR1))
  filter_upwards [Duration.sum_load_le h hij R (e.permCongr σ) _ hw one_pos] with k hk
  refine ⟨Duration.cellMass_nonneg h hij _ _ _ _ _ _ _, ?_⟩
  rw [Duration.cellMass_eq, orderedMass]
  refine le_trans ?_ (hk.trans (add_le_add_left hR _))
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Duration.bumps_le_one _ _ _ _))
    (div_nonneg (Circle.load_nonneg h hij _ _ _) (pow_nonneg ((Growth.profile h hij).double_pos R).le _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State
end
