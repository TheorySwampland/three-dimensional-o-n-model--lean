module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mark.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Table

/-! For two marks the rooted path integral is half the planar four-spin word.
The torus limit here is taken with both lattice sites fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Mark
open Duration (direction)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N}

/-- Opposite null directions in a single plane. -/
def planar (j : Fin N) : Fin 2 → Fin N → ℝ := ![direction j true, direction j false]

theorem swap_of_move (σ : Equiv.Perm (Fin 2)) (h : σ 0 ≠ 0) : σ = Equiv.swap 0 1 := by
  have h0 : σ 0 = 1 := by omega
  have h1 : σ 1 ≠ 1 := fun he =>
    σ.injective.ne (by decide : (1 : Fin 2) ≠ 0) (he.trans h0.symm)
  ext v
  fin_cases v
  · simpa using congrArg Fin.val h0
  · simp only [Fin.mk_one, Equiv.swap_apply_right]
    omega

theorem two_wheels :
    Circle.wheels (univ : Finset (Fin 2)) = {Equiv.swap 0 1} := by
  have h1 : (univ : Finset (Fin 2)) = {0, 1} := by decide
  have h2 : (Circle.wheels (univ : Finset (Fin 2))).card = 1 := by
    have hs := sum_wheels (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide)
      (singleton_nonempty _) (fun _ => (1 : ℕ))
    rw [h1]
    simpa [wheels_singleton] using hs
  obtain ⟨σ, hσ⟩ := card_eq_one.mp h2
  have hm : σ ∈ Circle.wheels univ := hσ.symm ▸ mem_singleton_self _
  exact hσ.trans (congrArg singleton (swap_of_move σ ((Circle.wheel_card hm).2 0)))

theorem pack_swap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) (x : Fin 2 → Site) :
    Circle.tour_pack h i j k (planar j) x univ univ =
      2 * Circle.load h i j k x (Equiv.swap 0 1) := by
  rw [Circle.tour_pack_movers h hij]
  rw [sum_eq_single_of_mem (Equiv.swap 0 1) (Circle.mem_all _)]
  · have hσ : Equiv.swap 0 1 ∈ Circle.wheels (univ : Finset (Fin 2)) := by rw [two_wheels]; simp
    have h1 : ∏ v, Circle.skew i (planar j v) (planar j (Equiv.swap 0 1 v)) = 4 := by
      rw [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show planar j 0 = direction j true from rfl, show planar j 1 = direction j false from rfl,
        Duration.skew_direction hij (by decide), Duration.skew_direction hij (by decide)]
      norm_num
    rw [h1, Circle.load, Circle.mass, (Circle.wheel_card hσ).1, pow_one]
    ring
  · intro σ _ hne
    have h0 : σ 0 = 0 := by_contra fun h => hne (swap_of_move _ h)
    rw [prod_eq_zero (mem_univ 0) (by rw [h0]; exact Circle.skew_self (Duration.direction_unit hij true)),
      zero_mul]

theorem path_swap (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (k : ℕ) (x y : Site) :
    Circle.tour_pack h i j k (planar j) ![x, y] univ univ =
      2 * ∫ t, t (dyadicProjection k x) ∂base h i j k y := by
  rw [pack_swap h hij]
  have h1 := Circle.mass_root (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    hij (Circle.strength h k) (fun l : Fin 2 => dyadicProjection k (![x, y] l)) 1
  rw [two_wheels, sum_singleton, show (univ.erase 1 : Finset (Fin 2)) = {0} by decide] at h1
  simp only [prod_singleton] at h1
  exact congrArg (2 * ·) h1

theorem path_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x y : Site) :
    Tendsto (fun k => ∫ t, t (dyadicProjection k x) ∂base h i j k y) atTop
      (𝓝 (Growth.table i j ν {x, x} {y, y} / 2)) := by
  have h1 := (Circle.tendsto_pack h hij (planar j) ![x, y] univ univ).div_const 2
  have he : Circle.read ν (fun l => Circle.null i (planar j l)) ![x, y] univ univ =
      ∫ s, Growth.labels i j {x, x} {y, y} s ∂ν.toMeasure := by
    rw [Circle.read]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Growth.labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    rw [show planar j 0 = Pi.single j (1 : ℝ) from rfl,
      show planar j 1 = Pi.single j (-1 : ℝ) from rfl,
      (Circle.look_coord hij _ _).1, (Circle.look_coord hij _ _).2]
    ring
  rw [he] at h1
  refine h1.congr fun k => ?_
  rw [path_swap h hij]
  ring

theorem clock_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R g : ℕ) (x y : Site) :
    Tendsto (fun k => (∫ t, time x t ∂(board h hij D R k g).kernel y) /
      double i j ν R ^ 2) atTop
      (𝓝 (Chain.mean i j ν R [.pole true x, .pole false y] / 2)) := by
  rw [Chain.mean_bare, div_right_comm]
  refine ((path_limit h hij x y).div_const _).congr fun k => ?_
  dsimp only [board]
  rw [integral_map (continuous_clip k).measurable.aemeasurable
    (continuous_time x).aestronglyMeasurable]
  exact congrArg (· / _) (integral_congr_ae ((clip_ae h i j k y).mono fun _ ht => by
    dsimp only [time]; rw [ht]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
