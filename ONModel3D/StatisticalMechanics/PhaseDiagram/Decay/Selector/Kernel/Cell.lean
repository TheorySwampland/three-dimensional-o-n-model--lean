module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel.Move

/-! Shrinking the test region to a point on the negative side of the reflecting
plane. The reflected Newton kernel is continuous throughout a neighborhood of the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Capacity
open scoped Classical ENNReal Topology

variable {α c ρ : ℝ} {p : Space}

theorem dyadic_room (g : ℕ) (p : Space) : p ∈ room g (Tensor.corner (2 ^ g) p) := by
  intro l
  have h1 : (Tensor.corner (2 ^ g) p l : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) * p l := Int.floor_le _
  have h2 : ((2 ^ g : ℕ) : ℝ) * p l < (Tensor.corner (2 ^ g) p l : ℝ) + 1 :=
    Int.lt_floor_add_one _
  push_cast at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1 (side_pos g).le
  have h4 := mul_le_mul_of_nonneg_left h2.le (side_pos g).le
  rw [scale_mul] at h3 h4
  exact ⟨h3, by rw [mul_add, mul_one] at h4; exact h4⟩

theorem exists_cube (g : ℕ) (x : Cell) : ∃ D : ℕ, x ∈ cube D g := by
  let D := (univ.sup fun l => (x l).natAbs) + 1
  refine ⟨D, mem_cube.mpr fun l => ?_⟩
  have h1 : (x l).natAbs < D := Nat.lt_succ_of_le (le_sup (f := fun l => (x l).natAbs) (mem_univ l))
  have h2 : D ≤ D * 2 ^ g := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem dyadic_half (hp : p 0 < 0) :
    ∀ᶠ g in atTop, ∃ D, Tensor.corner (2 ^ g) p ∈ half D g g := by
  filter_upwards [tendsto_side.eventually_lt_const (neg_pos.mpr hp)] with g hg
  let x := Tensor.corner (2 ^ g) p
  obtain ⟨D, hD⟩ := exists_cube g x
  refine ⟨D, mem_filter.mpr ⟨hD, ?_⟩⟩
  have h1 : side g * x 0 ≤ p 0 := (dyadic_room g p 0).1
  have h2 : (x 0 : ℝ) + 1 < 0 :=
    neg_of_mul_neg_right (by linarith : side g * ((x 0 : ℝ) + 1) < 0) (side_pos g).le
  rw [Nat.sub_self, pow_zero]
  exact_mod_cast h2

theorem bond_le {g : ℕ} {x : Cell} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u ∈ room g x, ∀ v ∈ room g x, ‖u - turn v‖⁻¹ ^ 2 ≤ M) :
    (bond g x x).toReal ≤ size g {x} ^ 2 * M := by
  have h1 : bond g x x ≤ ∫⁻ _u in room g x, ∫⁻ _v in room g x, ENNReal.ofReal M :=
    setLIntegral_mono' (measurableSet_room _ _) fun u hu =>
      setLIntegral_mono' (measurableSet_room _ _) fun v hv => ENNReal.ofReal_le_ofReal (h u hu v hv)
  rw [setLIntegral_const, setLIntegral_const, volume_room] at h1
  refine (ENNReal.toReal_mono (by finiteness) h1).trans_eq ?_
  have := side_pos g
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    ENNReal.toReal_ofReal (by positivity), size, card_singleton, Nat.cast_one]
  ring

theorem exists_cell (hp : p 0 < 0) (hα : 0 < α) (hρ : 0 < ρ)
    (hc : α ^ 2 * ‖p - turn p‖⁻¹ ^ 2 < c) :
    ∃ g D x, x ∈ half D g g ∧ (∀ u ∈ room g x, ‖u - p‖ ≤ ρ) ∧
      α ^ 2 * (core_square g {x}).toReal < size g {x} ^ 2 * c := by
  have hne : p ≠ turn p := fun h => by
    have h1 : p 0 = -p 0 := congrArg (fun u : Space => u 0) h
    linarith
  let M := (α ^ 2 * ‖p - turn p‖⁻¹ ^ 2 + c) / 2 / α ^ 2
  have hM : ‖p - turn p‖⁻¹ ^ 2 < M := (lt_div_iff₀' (by positivity)).mpr (by linarith)
  have hM' : α ^ 2 * M < c := by
    rw [show α ^ 2 * M = (α ^ 2 * ‖p - turn p‖⁻¹ ^ 2 + c) / 2 from mul_div_cancel₀ _ (by positivity)]
    linarith
  have hcont : ContinuousAt (fun z : Space × Space => ‖z.1 - turn z.2‖⁻¹ ^ 2) (p,p) :=
    ((continuousAt_fst.sub (continuous_turn.continuousAt.comp continuousAt_snd)).norm.inv₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).pow _
  have hball : {z : Space × Space | ‖z.1 - turn z.2‖⁻¹ ^ 2 < M} ∈ 𝓝 (p,p) :=
    hcont (gt_mem_nhds hM)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hball
  obtain ⟨g, hg, D, hx⟩ := (((tendsto_side.const_mul 3).eventually_lt_const
    (show 3 * (0:ℝ) < min ρ δ by rw [mul_zero]; exact lt_min hρ hδ)).and (dyadic_half hp)).exists
  let x := Tensor.corner (2 ^ g) p
  have h1 (u) (hu : u ∈ room g x) : dist u p < min ρ δ := (room_dist hu (dyadic_room g p)).trans_lt hg
  have h2 (u) (hu : u ∈ room g x) (v) (hv : v ∈ room g x) : ‖u - turn v‖⁻¹ ^ 2 ≤ M := by
    have h3 : (u, v) ∈ Metric.ball (p,p) δ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((lt_min_iff.mp (h1 u hu)).2) ((lt_min_iff.mp (h1 v hv)).2)
    have h4 := hd h3
    change ‖u - turn v‖⁻¹ ^ 2 < M at h4
    exact h4.le
  have hsize : 0 < size g {x} := by
    have := side_pos g
    rw [size, card_singleton]
    positivity
  refine ⟨g, D, x, hx, fun u hu => ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact (lt_min_iff.mp (h1 u hu)).1.le
  · rw [← sum_bond, sum_singleton, sum_singleton]
    refine (mul_le_mul_of_nonneg_left (bond_le ((sq_nonneg _).trans hM.le) h2)
      (sq_nonneg _)).trans_lt ?_
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left hM' (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Kernel
end
