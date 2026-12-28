module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate.Forward
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continue the calibrated first variation by ordinary transport
after the intermediate level. The same background is used throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Tuning Intermediate

variable {r C L A u η ε : ℝ} {k m j : ℕ} {V : ℕ → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {s : ∀ i, State (V i)} {g : ∀ i, V i →L[ℝ] V i}

theorem Evolution.continuation (h : Evolution s g m r C L)
    (hc : 0 ≤ C) (he : 0 < ε) (hu : 0 < u) (hη : 0 ≤ η) (hs : η ≤ 1)
    (ha : 1 ≤ A) (hl : u*L ≤ A) (hd : u*C^3 ≤ A) (hk : 2*A*η^k ≤ η)
    (hb : ∀ i ≤ m, ‖(s i).B‖ ≤ r ∧ ‖(s i).B‖ ≤ C * (η^2)^i)
    (hy : ∀ i ≤ m, ‖(s i).y‖ ≤ C * size ε u m i)
    (hp : ∀ i ≤ stop k m, ‖(s i).v - (s i).y‖ ≤ A * size ε u m i * (η^2)^i)
    (hj : j ≤ m) :
    ‖(s j).v - (s j).y‖ ≤ A * size ε u m j * η^j := by
  have hq (i : ℕ) : 0 < size ε u m i := mul_pos he (pow_pos hu _)
  let e i := ‖(s i).v - (s i).y‖ / size ε u m i
  have h0 (i) (hi : i ≤ stop k m) : e i ≤ A * (η^2)^i := by
    refine (div_le_iff₀ (hq i)).mpr ((hp i hi).trans_eq ?_)
    ring
  have hf (i) (_ : stop k m ≤ i) (hi : i < m) : e (i+1) ≤ A * (e i + (η^2)^i) := by
    have h1 : ‖(s i).v - (s i).y‖ = e i * size ε u m i := (div_mul_cancel₀ _ (hq i).ne').symm
    have h2 : 0 ≤ e i := div_nonneg (norm_nonneg _) (hq i).le
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left (hb i hi.le).2 hc) (hy i hi.le)
      (norm_nonneg _) (by positivity)
    refine (div_le_iff₀ (hq _)).mpr ((h.tangent hi (hb i hi.le).1).trans
      ((add_le_add le_rfl hh).trans ?_))
    rw [h1, step hi, mul_add A]
    have hm := add_le_add (mul_le_mul_of_nonneg_right hl h2)
      (mul_le_mul_of_nonneg_right hd (pow_nonneg (sq_nonneg η) i))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (hq (i+1)).le)
    exact le_of_eq (by ring)
  have hh := forward ha hη hs hk h0 hf hj
  exact ((div_le_iff₀ (hq j)).mp hh).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
