module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Shine

/-! Additivity of the reflected Newton square across refinements of a fixed
region. Using equality of the restricted volume measures takes care of the shared walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology

variable {g₀ g D b : ℕ} {U : Finset Cell} {x x' : Cell}

theorem parts_measure (hg : g₀ ≤ g) (p : Cell) :
    volume.restrict (room g₀ p) = ∑ x ∈ parts g₀ g p, volume.restrict (room g x) := by
  have h1 : IsFiniteMeasure (volume.restrict (room g₀ p)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_room]; exact ENNReal.ofReal_ne_top)
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr fun S hs => ?_) ?_
  · rw [Measure.restrict_apply hs, sum_apply]
    simp only [Measure.restrict_apply hs]
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)
    rintro y ⟨hy, h⟩
    obtain ⟨x, hx, hr⟩ := exists_part hg h
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hy, hr⟩
  · rw [sum_apply]
    simp only [Measure.restrict_apply_univ, volume_room, sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), card_parts,
      ← side_split hg, mul_comm (side g), mul_pow]

theorem region_refine (hg : g₀ ≤ g) (U : Finset Cell) (F : Space → ℝ≥0∞) :
    region g (refine_cells g₀ g U) F = region g₀ U F := by
  rw [region, region, sum_refine]
  refine sum_congr rfl fun p _ => ?_
  rw [parts_measure hg, lintegral_finsetSum_measure]

theorem echo_refine (hg : g₀ ≤ g) (U : Finset Cell) :
    echo g (refine_cells g₀ g U) = echo g₀ U :=
  funext fun x => region_refine hg U fun y => ENNReal.ofReal (‖x - turn y‖⁻¹ ^ 2)

theorem core_refine (hg : g₀ ≤ g) (U : Finset Cell) :
    core_square g (refine_cells g₀ g U) = core_square g₀ U := by
  unfold core_square
  rw [echo_refine hg]
  exact region_refine hg U _

theorem continuous_turn : Continuous turn := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi (f := fun y : Space => fun k => if k = (0 : Fin 3) then -y k else y k) fun k => ?_)
  split_ifs <;> fun_prop

/-- Contribution of two cells to the magnetic square. -/
def bond (g : ℕ) (x x' : Cell) : ℝ≥0∞ :=
  ∫⁻ y in room g x, ∫⁻ y' in room g x', ENNReal.ofReal (‖y - turn y'‖⁻¹ ^ 2)

theorem sum_bond (g : ℕ) (U : Finset Cell) :
    ∑ x ∈ U, ∑ x' ∈ U, bond g x x' = core_square g U := by
  have hm : Measurable (Function.uncurry (fun y y' : Space => ENNReal.ofReal (‖y - turn y'‖⁻¹ ^ 2))) := by
    have := continuous_turn
    unfold Function.uncurry
    fun_prop
  unfold core_square echo bond
  refine sum_congr rfl fun x _ => ?_
  exact (lintegral_finsetSum _ fun _ _ => hm.lintegral_prod_right).symm

theorem sum_bond_real (hb : b ≤ g₀) (hg : g₀ ≤ g) (hU : U ⊆ half D b g₀) :
    ∑ x ∈ refine_cells g₀ g U, ∑ x' ∈ refine_cells g₀ g U, (bond g x x').toReal =
      (core_square g₀ U).toReal := by
  have h1 := (sum_bond g (refine_cells g₀ g U)).trans (core_refine hg U)
  have h2 := core_ne_top hb hU
  rw [← h1] at h2
  rw [← h1]
  have h3 := ENNReal.sum_ne_top.mp h2
  rw [ENNReal.toReal_sum h3]
  exact sum_congr rfl fun x hx => (ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (h3 x hx))).symm

theorem bond_ne_top (hb : b ≤ g) (hx : x ∈ half D b g) (hx' : x' ∈ half D b g) :
    bond g x x' ≠ ∞ := by
  have h : ({x, x'} : Finset Cell) ⊆ half D b g := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [hx, hx']
  have h1 := core_ne_top hb h
  rw [← sum_bond] at h1
  exact ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp h1 x (by simp)) x' (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
