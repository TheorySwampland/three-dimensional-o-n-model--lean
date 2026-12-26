module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Cover
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Cell

/-! Normalization of the upper estimate from the rooted hit bound on the torus.
The logarithm in the capacity is twice the logarithm in the time of the tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {α δ : ℝ} {g a D b : ℕ} {x x' : Cell} {y : Site}

theorem factor_pos (hα : 0 < α) (ha : 1 ≤ a) : 0 < factor α a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have := Real.log_pos one_lt_two
  have := width_pos a
  rw [factor]
  positivity

theorem normalization (hα : 0 < α) (ha : 1 ≤ a) (hg : 2 * a ≤ g) :
    √(width a) / Real.log (1 / width a) = factor α a * count g a * side g ^ 3 * α := by
  have h1 : 1 / width a = (2 : ℝ) ^ (2 * a) := by
    rw [width, one_div, one_div, inv_pow, inv_inv]
  rw [mul_assoc (factor α a) (count g a), volume_tube hg, root_width, h1, Real.log_pow,
    factor]
  have := Real.log_pos one_lt_two
  have := width_pos a
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

theorem kernel_meets (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R m g : ℕ) (y : Site) (S : Finset Site) :
    ((board h hij D R m g).kernel y).real (meets m S) = Hit.weight h i j y S m := by
  change ((base h i j m y).map clip).real (meets m S) =
    (base h i j m y).real {t | ¬∀ s ∈ S, t (dyadicProjection m s) = 0}
  rw [measureReal_def, measureReal_def, Measure.map_apply (continuous_clip m).measurable
    (measurable_meets _ _)]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [clip_ae h i j m y] with t ht
  simp only [Set.mem_preimage, meets, Set.mem_ofPred_eq, time, ht]

theorem cost_room (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {R m : ℕ} (hc : (board h hij D R m g).cost x y ≠ 0) :
    Tensor.point R y ∈ room g x := by
  refine bump_room ?_
  intro h0
  apply hc
  simp [board, cost, h0]

theorem sites_inside (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {R m : ℕ} (hg : 2 * a ≤ g) (hs : y ∈ sites (board h hij D R m g) g a x) (l : Fin 3) :
    Tube.low (center g a x) (width a) l ≤ Tensor.point R y l ∧
    Tensor.point R y l ≤ Tube.high (center g a x) (width a) l := by
  obtain ⟨z, hz, h0⟩ := (mem_filter.mp hs).2
  exact stick_box (room_stick hg hz (cost_room h hij h0)) l

theorem sum_cost (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R m g : ℕ) (x : Cell) :
    (∑ y ∈ (board h hij D R m g).sites, (board h hij D R m g).cost x y) =
      fill D g x R / double i j ν R := by
  simp only [board, cost, fill, sum_div]

/-- The scale threshold for the uniform tube estimate. -/
theorem thin_tubes (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hα : 0 < α)
    (hδ : 0 < δ) (hh : Hit.TubeBound h i j) (D b : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ g : ℕ, 2 * a ≤ g → b ≤ g →
      ∀ᶠ A in State.lattice, ∀ x x' : Cell, tube g a x ⊆ half D b g → x' ∈ half D b g →
        ∀ y ∈ (board h hij D A.1 A.2 g).sites, (board h hij D A.1 A.2 g).cost (mirror x') y ≠ 0 →
          ((board h hij D A.1 A.2 g).kernel y).real
            (meets A.2 (sites (board h hij D A.1 A.2 g) g a x)) /
              double i j ν A.1 ≤
            Chain.coefficient i j ν A.1 * ((1 + δ) * (√(width a) / Real.log (1 / width a)) *
              ‖Tensor.point A.1 y - center g a x‖⁻¹ ^ 2) +
            δ * α * (√(width a) / Real.log (1 / width a)) * ((6 * D + 1 : ℝ)⁻¹ ^ 2) := by
  have hw : Tendsto width atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun a => width_pos a⟩
    exact tendsto_side.comp (tendsto_atTop_mono (f := id) (fun i => by dsimp; omega) tendsto_id)
  filter_upwards [hw.eventually (hh (6 * D + 1) (side b) δ (side_pos b) hδ),
    eventually_ge_atTop 1] with a hat ha g hg hb
  have hn : 0 < √(width a) / Real.log (1 / width a) := by
    rw [normalization hα ha hg]
    have := count_pos g a
    have := side_pos g
    have := factor_pos hα ha
    positivity
  let η := δ * α * (√(width a) / Real.log (1 / width a)) * ((6 * D + 1 : ℝ)⁻¹ ^ 2)
  have hη : 0 < η := by unfold η; positivity
  rw [State.lattice_iff]
  filter_upwards [hat η hη] with R hR
  let B := board h hij D R 0 g
  have h1 : ∀ᶠ m in atTop, ∀ x ∈ cube D g, ∀ x' ∈ half D b g, ∀ y ∈ B.sites,
      tube g a x ⊆ half D b g → B.cost (mirror x') y ≠ 0 →
        Hit.weight h i j y (sites B g a x) m / double i j ν R ≤
          Chain.coefficient i j ν R * ((1 + δ) * (√(width a) / Real.log (1 / width a)) *
            ‖Tensor.point R y - center g a x‖⁻¹ ^ 2) + η := by
    refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun x' hx' =>
      (eventually_all_finset _).mpr fun y _ => ?_
    by_cases hc : tube g a x ⊆ half D b g ∧ B.cost (mirror x') y ≠ 0
    · obtain ⟨h1, h2⟩ := separation hb hg hc.1 hx' (cost_room h hij hc.2)
      exact (hR (center g a x) y h1 h2 (sites B g a x) fun _ hs => sites_inside h hij hg hs).mono
        fun _ ht _ _ => ht
    · exact .of_forall fun _ h1 h2 => (hc ⟨h1, h2⟩).elim
  filter_upwards [h1] with m hm x x' hx hx' y hy hc
  rw [kernel_meets]
  exact hm x (mem_filter.mp (hx self_mem_tube)).1 x' hx' y hy hx hc

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
