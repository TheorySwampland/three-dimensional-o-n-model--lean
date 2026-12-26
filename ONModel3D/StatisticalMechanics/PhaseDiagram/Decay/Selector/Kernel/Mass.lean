module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Two
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Total

/-! The total mass of the two rooted windows after the torus limit. It is
half the two-point function of the double labels, smeared by the two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Capacity Mark
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D R g g₀ : ℕ} {P U : Finset Cell} {c : ℝ}

/-- The Riemann weight of one lattice site. -/
def sample (R g : ℕ) (x : Cell) (u : Site) : ℝ := bump g x (Tensor.point R u) / (R : ℝ) ^ 3

theorem sample_nonneg (R g : ℕ) (x : Cell) (u : Site) : 0 ≤ sample R g x u :=
  div_nonneg (bump_nonneg _ _ _) (by positivity)

theorem sample_room (x : Cell) (u : Site) (hs : sample R g x u ≠ 0) :
    Tensor.point R u ∈ room g x := bump_room (fun h => hs (by rw [sample, h, zero_div]))

/-- Two cells smeared on the lattice, with the second reflected. -/
def value (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R g : ℕ)
    (x x' : Cell) : ℝ :=
  ∑ y ∈ box ((4 * D + 1) * R), ∑ u ∈ box ((4 * D + 1) * R),
    sample R g (mirror x') y * sample R g x u *
      (Chain.mean i j ν R [.pole true u, .pole false y] / 2)

theorem cell_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R g : ℕ) (x x' : Cell) :
    Tendsto (fun k => let B := board h hij D R k g
      ∑ y ∈ B.sites, B.cost (mirror x') y * ∫ t, B.spent x t ∂B.kernel y) atTop
      (𝓝 (value i j ν D R g x x')) := by
  let S := box ((4 * D + 1) * R)
  have h1 := tendsto_finsetSum S fun y _ => tendsto_finsetSum S fun u _ =>
    (clock_limit h hij D R g u y).const_mul (sample R g (mirror x') y * sample R g x u)
  refine h1.congr fun k => sum_congr rfl fun y _ => ?_
  let B := board h hij D R k g
  have hi (u) : Integrable (fun t => B.cost x u * time u t) (B.kernel y) :=
    (continuous_const.mul (continuous_time u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Board.spent]
  rw [integral_finsetSum _ fun u _ => hi u, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_const_mul]
  dsimp only [B, board, cost, sample]
  ring

theorem mass_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R g : ℕ) (P : Finset Cell) :
    Tendsto (fun k => ((board h hij D R k g).joint P).real Set.univ) atTop
      (𝓝 (∑ x ∈ P, ∑ x' ∈ P, value i j ν D R g x x')) := by
  refine (tendsto_finsetSum P fun x _ => tendsto_finsetSum P fun x' _ =>
    cell_limit h hij D R g x x').congr fun k => ?_
  have h1 := ((board h hij D R k g).integral_joint P (F := fun _ => (1 : ℝ))
    fun _ _ => continuous_const).2
  simpa only [mul_one, integral_const, smul_eq_mul] using h1.symm

/-- A lower bound for the two-point function on the sites of the two regions. -/
def Floor (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (g₀ : ℕ)
    (U : Finset Cell) (R : ℕ) (c : ℝ) : Prop :=
  ∀ x ∈ U, ∀ x' ∈ U, ∀ u y : Site, Tensor.point R u ∈ room g₀ x →
    turn (Tensor.point R y) ∈ room g₀ x' →
      c ≤ Chain.mean i j ν R [.pole true u, .pole false y] / 2

theorem value_ge (hf : Floor i j ν g₀ U R c) (hg : g₀ ≤ g) (hP : P ⊆ refine_cells g₀ g U)
    (D : ℕ) : (∑ x ∈ P, fill D g x R) * (∑ x' ∈ P, fill D g (mirror x') R) * c ≤
      ∑ x ∈ P, ∑ x' ∈ P, value i j ν D R g x x' := by
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun x' hx' => ?_
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp (hP hx)
  obtain ⟨p', hp', hxp'⟩ := mem_biUnion.mp (hP hx')
  rw [fill, fill, mul_sum, sum_mul, value]
  refine sum_le_sum fun y _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun u _ => ?_
  change sample R g x u * sample R g (mirror x') y * c ≤ _
  rw [mul_comm (sample R g x u)]
  by_cases h : sample R g x u = 0
  · simp [h]
  by_cases h' : sample R g (mirror x') y = 0
  · simp [h']
  exact mul_le_mul_of_nonneg_left (hf p hp p' hp' u y (parts_room hg hxp (sample_room x u h))
    (parts_room hg hxp' (turn_room_mirror (sample_room _ _ h'))))
      (mul_nonneg (sample_nonneg _ _ _ _) (sample_nonneg _ _ _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
