module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Cross

/-! Approximation of the reflected Newton square by the magnetic pairings on a
region at positive distance from the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset MeasureTheory Filter
open Mass (Space)
open scoped Classical ENNReal Topology

variable {α : ℝ} {H : ℕ → ℝ} {D b g : ℕ} {U : Finset Cell} {Q : Square}
  {x y : Space} {p p' : Cell} {T : Soup α H D b}

theorem norm_turn (hb : b ≤ g) (hp : p ∈ half D b g) (hp' : p' ∈ half D b g)
    (hx : x ∈ room g p) (hy : y ∈ room g p') : side b ≤ ‖x - turn y‖ := by
  refine le_trans ?_ (Mass.coord_le _ 0)
  rw [PiLp.sub_apply]
  have h1 : turn y 0 = -y 0 := rfl
  rw [h1]
  have h2 := neg_le_abs (x 0 - -y 0)
  linarith [room_half hb hp hx, room_half hb hp' hy, side_pos b]

theorem echo_bound (hb : b ≤ g) (hU : U ⊆ half D b g) (hp : p ∈ U) (hx : x ∈ room g p) :
    echo g U x ≤ ENNReal.ofReal ((side b)⁻¹ ^ 2) * ENNReal.ofReal (size g U) := by
  rw [← region_const]
  exact region_mono fun _ hp' _ hy => ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) (inv_anti₀ (side_pos b) (norm_turn hb (hU hp) (hU hp') hx hy)) _)

theorem echo_ne_top (hb : b ≤ g) (hU : U ⊆ half D b g) (hp : p ∈ U) (hx : x ∈ room g p) :
    echo g U x ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (echo_bound hb hU hp hx)

theorem core_ne_top (hb : b ≤ g) (hU : U ⊆ half D b g) : core_square g U ≠ ∞ :=
  region_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    fun _ hp _ hx => echo_bound hb hU hp hx

theorem ray_sum (hQ : T.fair Q) (x : Space) : ∑ i, Q.ray i x =
    ENNReal.ofReal (∑ i, Q.first i x * Q.second i x) := by
  have hp := (T.potential _ hQ).2.1
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hp i x).1.le (hp i x).2.le]
  exact sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hp i x).1.le).symm

theorem region_ray (hQ : T.fair Q) (g : ℕ) (U : Finset Cell) (δ : ℝ) :
    region g U (fun x => (∑ i, Q.ray i x) + ENNReal.ofReal δ) =
      shine g U Q + ENNReal.ofReal δ * ENNReal.ofReal (size g U) := by
  have hc := (T.potential _ hQ).1
  have hm (i : Fin Q.card) : Measurable (Q.ray i) :=
    (hc i).1.measurable.ennreal_ofReal.mul (hc i).2.measurable.ennreal_ofReal
  rw [← region_const, shine, region, region]
  simp only [region, lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ => hm i,
    sum_add_distrib]
  rw [sum_comm]

theorem core_le_shine (hQ : T.fair Q) (hb : b ≤ g) (hU : U ⊆ half D b g) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ U, ∀ x ∈ room g p, |∑ i, Q.first i x * Q.second i x - (echo g U x).toReal| ≤ δ) :
    (core_square g U).toReal ≤ (shine g U Q).toReal + δ * size g U := by
  have hp := (T.potential _ hQ).2.1
  have h1 : core_square g U ≤ region g U (fun x => (∑ i, Q.ray i x) + ENNReal.ofReal δ) := by
    refine region_mono fun p hp' x hx => ?_
    rw [ray_sum hQ, ← ENNReal.ofReal_add
      (sum_nonneg fun i _ => mul_nonneg (hp i x).1.le (hp i x).2.le) hδ,
      ← ENNReal.ofReal_toReal (echo_ne_top hb hU hp' hx)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h p hp' x hx)).1])
  rw [region_ray hQ] at h1
  have h2 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := δ)) (ENNReal.ofReal_ne_top (r := size g U))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨shine_ne_top hQ _ _, h2⟩) h1).trans_eq ?_
  rw [ENNReal.toReal_add (shine_ne_top hQ _ _) h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (size_nonneg _ _)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
