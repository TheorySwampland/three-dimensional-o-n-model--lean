module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Target

/-! Geometry of a tube and its opposite root. On the scale of the distance from
the reflecting plane, the displacement of the root and of the center of the tube
causes a vanishing relative error in the Newton square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology

variable {g D b a : ℕ} {x x' : Cell} {u v y : Space}

theorem turn_turn (y : Space) : turn (turn y) = y := by
  ext k
  simp only [turn, PiLp.toLp_apply]
  split_ifs <;> simp

theorem turn_room (hy : y ∈ room g x) : turn y ∈ room g (mirror x) := by
  intro k
  have h : side g * x k ≤ y k ∧ y k ≤ side g * x k + side g := hy k
  change side g * mirror x k ≤ turn y k ∧ turn y k ≤ side g * mirror x k + side g
  simp only [mirror_apply, turn, PiLp.toLp_apply]
  split_ifs
  · push_cast
    constructor <;> linarith
  · exact h

theorem turn_room_mirror (hy : y ∈ room g (mirror x)) : turn y ∈ room g x := by
  simpa only [mirror_mirror] using turn_room hy

theorem room_dist (hu : u ∈ room g x) (hv : v ∈ room g x) : dist u v ≤ 3 * side g := by
  have h (k : Fin 3) : |(u - v) k| ≤ side g := by
    have h1 : side g * x k ≤ u k ∧ u k ≤ side g * x k + side g := hu k
    have h2 : side g * x k ≤ v k ∧ v k ≤ side g * x k + side g := hv k
    rw [PiLp.sub_apply]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [dist_eq_norm]
  exact (Mass.norm_le_sum _).trans (by linarith [h 0, h 1, h 2])

theorem root_width (a : ℕ) : √(width a) = length a := by
  have h : width a = length a ^ 2 := by rw [length, width, ← pow_mul, Nat.mul_comm]
  rw [h, Real.sqrt_sq (length_pos a).le]

/-- The center, in continuum units, of the unique tube containing x. -/
def center (g a : ℕ) (x : Cell) : Space := WithLp.toLp 2 fun k =>
  corner g a x k + Mass.sides (width a) (length a) k / 2

theorem center_mem (g a : ℕ) (x : Cell) : center g a x ∈ stick g a x := by
  intro k
  have h : 0 < Mass.sides (width a) (length a) k := by
    fin_cases k
    exacts [width_pos _, width_pos _, length_pos _]
  change corner g a x k ≤ center g a x k ∧ center g a x k ≤
    corner g a x k + Mass.sides (width a) (length a) k
  simp only [center, PiLp.toLp_apply]
  constructor <;> linarith

theorem stick_box (hu : u ∈ stick g a x) (k : Fin 3) :
    Tube.low (center g a x) (width a) k ≤ u k ∧ u k ≤ Tube.high (center g a x) (width a) k := by
  obtain ⟨h1, h2⟩ := hu k
  fin_cases k <;>
    simp [Tube.low, Tube.high, root_width, center, Mass.sides] at h1 h2 ⊢ <;> constructor <;> linarith

theorem separation (hb : b ≤ g) (ha : 2 * a ≤ g) (hx : tube g a x ⊆ half D b g)
    (hx' : x' ∈ half D b g) (hy : y ∈ room g (mirror x')) :
    ‖y - center g a x‖ ≤ 6 * D + 1 ∧ side b ≤ ‖y - center g a x‖ := by
  obtain ⟨p, hp, hc⟩ := exists_room ha (center_mem g a x)
  constructor
  · refine (norm_sub_le _ _).trans ?_
    linarith [room_norm (mem_filter.mp (hx hp)).1 hc,
      room_norm (mirror_cube (mem_filter.mp hx').1) hy]
  · have h := norm_turn hb (hx hp) hx' hc (turn_room_mirror hy)
    rwa [turn_turn, norm_sub_rev] at h

theorem distance_le (ha : 2 * a ≤ g) (hy : y ∈ room g (mirror x'))
    (hu : u ∈ room g x) (hv : v ∈ room g x') :
    ‖u - turn v‖ ≤ ‖y - center g a x‖ + 6 * length a := by
  have h1 := stick_dist (room_stick ha self_mem_tube hu) (center_mem g a x)
  have h2 := room_dist hy (turn_room hv)
  have h3 : side g ≤ length a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (show a ≤ g by omega)
  have h4 := dist_triangle u (center g a x) (turn v)
  have h5 := dist_triangle (center g a x) y (turn v)
  rw [dist_comm (center g a x) y] at h5
  rw [← dist_eq_norm, ← dist_eq_norm]
  linarith

theorem bond_ge (hb : b ≤ g) (hx : x ∈ half D b g) (hx' : x' ∈ half D b g)
    {r : ℝ} (h : ∀ u ∈ room g x, ∀ v ∈ room g x', ‖u - turn v‖ ≤ r) :
    side g ^ 6 * r⁻¹ ^ 2 ≤ (bond g x x').toReal := by
  have h1 : (∫⁻ _u in room g x, ∫⁻ _v in room g x', ENNReal.ofReal (r⁻¹ ^ 2)) ≤ bond g x x' := by
    refine setLIntegral_mono' (measurableSet_room _ _) fun u hu =>
      setLIntegral_mono' (measurableSet_room _ _) fun v hv => ?_
    have hp := (side_pos b).trans_le (norm_turn hb hx hx' hu hv)
    have hr := hp.trans_le (h u hu v hv)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (inv_anti₀ hp (h u hu v hv)) 2)
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono (bond_ne_top hb hx hx') h1)
  have hs := side_pos g
  rw [setLIntegral_const, setLIntegral_const, volume_room, volume_room, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  ring

theorem bond_compare (hb : b ≤ g) (ha : 2 * a ≤ g) (hx : tube g a x ⊆ half D b g)
    (hx' : x' ∈ half D b g) (hy : y ∈ room g (mirror x')) {δ : ℝ} (hδ : 0 < δ)
    (hl : 6 * length a ≤ δ * side b) :
    side g ^ 6 * ‖y - center g a x‖⁻¹ ^ 2 ≤ (1 + δ) ^ 2 * (bond g x x').toReal := by
  have hs := (separation hb ha hx hx' hy).2
  have h1 : ∀ u ∈ room g x, ∀ v ∈ room g x', ‖u - turn v‖ ≤ (1 + δ) * ‖y - center g a x‖ := by
    intro u hu v hv
    linarith [distance_le ha hy hu hv, mul_le_mul_of_nonneg_left hs hδ.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (bond_ge hb (hx self_mem_tube) hx' h1)
    (sq_nonneg _))
  rw [mul_inv, mul_pow]
  have := (side_pos b).trans_le hs
  field_simp

theorem core_pos {U : Finset Cell} (hb : b ≤ g) (hU : U ⊆ half D b g) (h : U.Nonempty) : 0 < (core_square g U).toReal := by
  obtain ⟨x, hx⟩ := h
  have hd : (0 : ℝ) < 6 * D + 1 := by positivity
  have hs := side_pos g
  have h1 := bond_ge hb (hU hx) (hU hx) (r := 6 * D + 1) fun u hu v hv => by
    refine (norm_sub_le _ _).trans ?_
    linarith [room_norm (mem_filter.mp (hU hx)).1 hu,
      room_norm (mirror_cube (mem_filter.mp (hU hx)).1) (turn_room hv)]
  have h2 : bond g x x ≤ core_square g U := by
    rw [← sum_bond]
    exact (single_le_sum (f := fun z => bond g x z) (fun _ _ => zero_le) hx).trans
      (single_le_sum (f := fun z => ∑ w ∈ U, bond g z w) (fun _ _ => zero_le) hx)
  exact (lt_of_lt_of_le (by positivity) h1).trans_le (ENNReal.toReal_mono (core_ne_top hb hU) h2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Capacity
end
