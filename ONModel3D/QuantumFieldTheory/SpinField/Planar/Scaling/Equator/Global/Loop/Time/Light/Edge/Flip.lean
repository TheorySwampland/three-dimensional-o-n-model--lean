module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The flip and averaging projection of a single bit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

variable {α : Type*} [DecidableEq α] {u : Finset α} {i : α}

/-- Flip the bit at `i` and preserve all other coordinates. -/
def flip (hi : i ∈ u) : UniqueCFT.Entropy.Pattern u ≃ UniqueCFT.Entropy.Pattern u where
  toFun q j := if j = ⟨i, hi⟩ then !q j else q j
  invFun q j := if j = ⟨i, hi⟩ then !q j else q j
  left_inv q := funext fun j => by by_cases h : j = ⟨i, hi⟩ <;> simp [h]
  right_inv q := funext fun j => by by_cases h : j = ⟨i, hi⟩ <;> simp [h]

theorem flip_apply (hi : i ∈ u) (q : UniqueCFT.Entropy.Pattern u) (j : u) :
    flip hi q j = if j = ⟨i, hi⟩ then !q j else q j := rfl

theorem flip_flip (hi : i ∈ u) (q : UniqueCFT.Entropy.Pattern u) :
    flip hi (flip hi q) = q :=
  (flip hi).left_inv q

/-- The operator induced by permutation of the bit patterns. -/
def swap (hi : i ∈ u) : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) →L[ℂ]
    EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip hi)).toLinearIsometry.toContinuousLinearMap

theorem swap_apply (hi : i ∈ u) (x : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u))
    (q : UniqueCFT.Entropy.Pattern u) : swap hi x q = x (flip hi q) := rfl

theorem swap_mul_self (hi : i ∈ u) : swap hi * swap hi = 1 := by
  ext x q
  change swap hi (swap hi x) q = x q
  rw [swap_apply, swap_apply, flip_flip]

theorem swap_star (hi : i ∈ u) : star (swap hi) = swap hi := by
  have h : star (swap hi) * swap hi = 1 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip hi)).toLinearIsometry.adjoint_comp_self
  calc
    _ = (star (swap hi) * swap hi) * swap hi := by rw [mul_assoc, swap_mul_self, mul_one]
    _ = _ := by rw [h, one_mul]

theorem swap_norm (hi : i ∈ u) : ‖swap hi‖ ≤ 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (flip hi)).toLinearIsometry.norm_toContinuousLinearMap_le

/-- Average a vector over the two values of the selected bit. -/
def average (hi : i ∈ u) : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) →L[ℂ]
    EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) :=
  (1/2 : ℂ) • (1 + swap hi)

theorem average_apply (hi : i ∈ u) (x : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u))
    (q : UniqueCFT.Entropy.Pattern u) :
    average hi x q = (1/2 : ℂ) * (x q + x (flip hi q)) := by
  rw [average]
  change (1/2 : ℂ) * (x q + swap hi x q) = _
  rw [swap_apply]

theorem average_mul_self (hi : i ∈ u) : average hi * average hi = average hi := by
  ext x q
  change average hi (average hi x) q = average hi x q
  simp only [average_apply, flip_flip]
  ring

theorem average_star (hi : i ∈ u) : star (average hi) = average hi := by
  have h : star (1/2 : ℂ) = 1/2 := by simp
  rw [average, star_smul, h, ContinuousLinearMap.star_eq_adjoint, map_add,
    ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.star_eq_adjoint, swap_star]

theorem average_norm (hi : i ∈ u) : ‖average hi‖ ≤ 1 := by
  rw [average, norm_smul]
  have hid : ‖(1 : EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u) →L[ℂ]
      EuclideanSpace ℂ (UniqueCFT.Entropy.Pattern u))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsum := (norm_add_le _ (swap hi)).trans (add_le_add hid (swap_norm hi))
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by rw [norm_div]; norm_num
  rw [hhalf]
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
