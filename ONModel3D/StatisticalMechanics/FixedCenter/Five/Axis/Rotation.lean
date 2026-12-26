module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Geometry
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
import Mathlib.Tactic.LinearCombination

/-! Rotate the two real axes and the two imaginary axes through the same angle.
A separate rotation within the second plane will average over its phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory LeeYang Real
open LayerBridge.Capacity (turn turn_zero turn_other turn_apply integral_turn exchange)

variable {V E : Type} {a b : Fin (4 : ℕ+)}

/-- Rotate one pair of coordinates by a common angle at all sites. -/
def twist (a b : Fin (4 : ℕ+)) (t : ℝ) (σ : V → Spin 4) := turn a b (fun _ => 1) t σ

theorem twist_pair (hab : a ≠ b) (t : ℝ) (σ : V → Spin 4) (i : V) :
    (twist a b t σ i).val a = cos t * (σ i).val a - sin t * (σ i).val b ∧
    (twist a b t σ i).val b = sin t * (σ i).val a + cos t * (σ i).val b := by
  obtain ⟨h1,h2⟩ := Large.Radial.turn_solve hab t σ i
  unfold twist
  constructor
  · linear_combination cos t * h1 - sin t * h2 -
      (turn a b (fun _ => 1) t σ i).val a * sin_sq_add_cos_sq t
  · linear_combination sin t * h1 + cos t * h2 -
      (turn a b (fun _ => 1) t σ i).val b * sin_sq_add_cos_sq t

theorem continuous_twist (a b : Fin (4 : ℕ+)) (t : ℝ) :
    Continuous (twist (V := V) a b t) :=
  (LayerBridge.Capacity.continuous_turn a b (fun _ : V => 1)).comp
    (continuous_const.prodMk continuous_id)

theorem integral_twist [Fintype V] (a b : Fin (4 : ℕ+)) (t : ℝ) (F : (V → Spin 4) → ℝ) :
    ∫ σ, F (twist a b t σ) ∂prior V 4 = ∫ σ, F σ ∂prior V 4 :=
  integral_turn a b (fun _ => 1) t F

theorem exchange_twist [Fintype E] (u v : E → V) (J : E → ℝ)
    (a b : Fin (4 : ℕ+)) (t : ℝ) (σ : V → Spin 4) :
    exchange u v J (twist a b t σ) = exchange u v J σ := by
  simp only [exchange, twist, turn_apply, LinearIsometryEquiv.inner_map_map]

/-- The simultaneous rotation sends the first plane to the second at π/2. -/
def swing (t : ℝ) (σ : V → Spin 4) := twist 0 2 t (twist 1 3 t σ)

theorem continuous_swing (t : ℝ) : Continuous (swing (V := V) t) :=
  (continuous_twist 0 2 t).comp (continuous_twist 1 3 t)

theorem integral_swing [Fintype V] (t : ℝ) (F : (V → Spin 4) → ℝ) :
    ∫ σ, F (swing t σ) ∂prior V 4 = ∫ σ, F σ ∂prior V 4 :=
  (integral_twist 1 3 t (fun σ => F (twist 0 2 t σ))).trans (integral_twist 0 2 t F)

theorem exchange_swing [Fintype E] (u v : E → V) (J : E → ℝ) (t : ℝ) (σ : V → Spin 4) :
    exchange u v J (swing t σ) = exchange u v J σ := by
  rw [swing, exchange_twist, exchange_twist]

theorem swing_zero (σ : V → Spin 4) : swing 0 σ = σ := by rw [swing, twist, turn_zero, twist, turn_zero]

theorem swing_a (t : ℝ) (σ : V → Spin 4) (i : V) :
    (swing t σ i).val 0 = cos t * (σ i).val 0 - sin t * (σ i).val 2 := by
  rw [swing, (twist_pair axes.ac _ _ _).1, twist, turn_other axes.ab axes.ad,
    turn_other axes.bc.symm axes.cd]

theorem swing_b (t : ℝ) (σ : V → Spin 4) (i : V) :
    (swing t σ i).val 1 = cos t * (σ i).val 1 - sin t * (σ i).val 3 := by
  rw [swing, twist, turn_other axes.ab.symm axes.bc, (twist_pair axes.bd _ _ _).1]

theorem swing_c (t : ℝ) (σ : V → Spin 4) (i : V) :
    (swing t σ i).val 2 = sin t * (σ i).val 0 + cos t * (σ i).val 2 := by
  rw [swing, (twist_pair axes.ac _ _ _).2, twist, turn_other axes.ab axes.ad,
    turn_other axes.bc.symm axes.cd]

theorem swing_d (t : ℝ) (σ : V → Spin 4) (i : V) :
    (swing t σ i).val 3 = sin t * (σ i).val 1 + cos t * (σ i).val 3 := by
  rw [swing, twist, turn_other axes.ad.symm axes.cd.symm, (twist_pair axes.bd _ _ _).2]

theorem swing_add (t h : ℝ) (σ : V → Spin 4) : swing (t+h) σ = swing t (swing h σ) := by
  funext i
  apply Subtype.ext
  ext j
  have hj : ∀ k : Fin (4 : ℕ+), k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hj j with rfl | rfl | rfl | rfl <;>
    simp only [swing_a, swing_b, swing_c, swing_d, cos_add, sin_add] <;> ring

theorem left_swing (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    left d (swing t σ) i = cos t ^ 2 * left d σ i + sin t ^ 2 * right d σ i -
      2 * cos t * sin t * cross d σ i := by
  simp only [left, right, cross, Moderate.planar, swing_a, swing_b]
  ring

theorem right_swing (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    right d (swing t σ) i = sin t ^ 2 * left d σ i + cos t ^ 2 * right d σ i +
      2 * cos t * sin t * cross d σ i := by
  simp only [left, right, cross, Moderate.planar, swing_c, swing_d]
  ring

theorem cross_swing (d : V → ℝ) (t : ℝ) (σ : V → Spin 4) (i : V) :
    cross d (swing t σ) i = cos t * sin t * (left d σ i - right d σ i) +
      (cos t ^ 2 - sin t ^ 2) * cross d σ i := by
  simp only [left, right, cross, Moderate.planar, swing_a, swing_b, swing_c, swing_d]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
