module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position.Comparison

/-! On a graph folded without fixed sites, the current through a self-reflected
edge has a nonnegative correlation with one half of the mirror-odd current
between two sites of one side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum

open MeasureTheory PhaseDiagram XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Graph)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position

variable {I E : Type} (F : Fold I) {u v : I}

/-- The sine of the angle from `y` to `x`. -/
def slip (x y : I) (z : I → Circle) : ℝ := im (z x / z y)

theorem slip_swap (x y : I) (z : I → Circle) : slip y x z = -slip x y z := by
  simp only [slip, ← inv_div (z x) (z y), im, Circle.coe_inv_eq_conj, Complex.conj_im]

theorem continuous_slip (x y : I) : Continuous (slip x y) :=
  continuous_im.comp ((continuous_apply x).div' (continuous_apply y))

/-- The folded product of a cosine at `u` and a sine at `v`. -/
def mixed (u v : I) (z : I → Circle) : ℝ :=
  (slip v (F.mirror u) z + slip v u z - slip (F.mirror v) u z -
    slip (F.mirror v) (F.mirror u) z) / 4

theorem continuous_mixed (u v : I) : Continuous (mixed F u v) :=
  ((((continuous_slip _ _).add (continuous_slip _ _)).sub (continuous_slip _ _)).sub
    (continuous_slip _ _)).div_const 4

/-- The mirror-odd part of a current is a difference of two folded products. -/
theorem mixed_sub (u v : I) (z : I → Circle) :
    mixed F u v z - mixed F v u z =
      (slip v u z - slip v u (z ∘ F.mirror)) / 2 := by
  have h : slip v u (z ∘ F.mirror) = slip (F.mirror v) (F.mirror u) z := rfl
  rw [h, mixed, mixed, slip_swap v (F.mirror u), slip_swap v u, slip_swap (F.mirror v) u,
    slip_swap (F.mirror v) (F.mirror u)]
  ring

theorem mixed_mirror (u v : I) (z : I → Circle) :
    mixed F u v (z ∘ F.mirror) = -mixed F u v z := by
  have h (x y : I) : slip x y (z ∘ F.mirror) = slip (F.mirror x) (F.mirror y) z := rfl
  simp only [mixed, h, F.involutive u, F.involutive v]
  ring

private theorem four_sines (a b p q : Circle) :
    im (b * q / (a * p⁻¹)) + im (b * q / (a * p)) - im (b * q⁻¹ / (a * p)) -
      im (b * q⁻¹ / (a * p⁻¹)) = 4 * (re (a / b) * (re p * im q)) := by
  simp only [re, im, div_eq_mul_inv, mul_inv, inv_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem mixed_angles (z : Fold.Pair I) (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) :
    mixed F u v (F.angles z) = re (F.center z u / F.center z v) *
      (re (F.offset z u) * im (F.offset z v)) := by
  simp only [mixed, slip, F.angles_apply, F.center_mirror, F.phase_mirror, F.phase_near z hu,
    F.phase_near z hv]
  rw [four_sines, mul_div_cancel_left₀ _ four_ne_zero]

/-- The sign of a side of the mirror. -/
def side (u : I) : ℝ := if F.level u ≤ 0 then 1 else -1

variable (g : Graph I E)

/-- The current of an edge from the far side to the near side of the mirror. -/
def flux (e : E) (z : I → Circle) : ℝ :=
  (side F (g.left e) - side F (g.right e)) / 2 * slip (g.left e) (g.right e) z

theorem continuous_flux (e : E) : Continuous (flux F g e) :=
  continuous_const.mul (continuous_slip _ _)

variable {F g}

theorem side_eq (hf : ∀ x, F.level x ≠ 0) (h : F.commonSide u v) : side F u = side F v := by
  have hu := hf u
  have hv := hf v
  unfold side
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem flux_zero (hf : ∀ x, F.level x ≠ 0) {e : E}
    (h : F.commonSide (g.left e) (g.right e)) (z : I → Circle) : flux F g e z = 0 := by
  rw [flux, side_eq hf h, sub_self, zero_div, zero_mul]

theorem flux_mirror {e : E} (h : F.mirror (g.left e) = g.right e) (z : I → Circle) :
    flux F g e (z ∘ F.mirror) = -flux F g e z := by
  have h' : slip (g.left e) (g.right e) (z ∘ F.mirror) =
      slip (F.mirror (g.left e)) (F.mirror (g.right e)) z := rfl
  rw [flux, flux, h', ← h, F.involutive, slip_swap (g.left e), mul_neg]

private theorem sine_double (p : Circle) : im (p / p⁻¹) = 2 * (re p * im p) := by
  simp only [re, im, div_eq_mul_inv, inv_inv, Circle.coe_mul, Complex.mul_im]
  ring

private theorem sine_double_inv (p : Circle) : im (p⁻¹ / p) = -(2 * (re p * im p)) := by
  simp only [re, im, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem flux_angles (hf : ∀ x, F.level x ≠ 0) {e : E} (h : F.mirror (g.left e) = g.right e)
    (z : Fold.Pair I) : flux F g e (F.angles z) =
      2 * (re (F.offset z (g.left e)) * im (F.offset z (g.left e))) := by
  have hl := F.flip (g.left e)
  have h0 := hf (g.left e)
  rw [flux, ← h, slip, F.angles_apply, F.angles_apply, F.center_mirror, F.phase_mirror,
    mul_div_mul_left_eq_div, side, side, hl]
  rcases lt_or_gt_of_ne h0 with hn | hn
  · rw [ite_eq_left hn.le, ite_eq_right (by omega), F.phase_near z hn.le, sine_double]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), F.phase_far z hn.le, inv_inv,
      sine_double_inv]
    ring

variable [Fintype I] [Fintype E]

theorem flux_mixed_nonneg (hg : F.Compatible g) (hf : ∀ x, F.level x ≠ 0)
    (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) (e : E) :
    0 ≤ ∫ z, flux F g e z * mixed F u v z * angleWeight g.charge g.coupling 1 z ∂product I := by
  by_cases hs : F.commonSide (g.left e) (g.right e)
  · simp only [flux_zero hf hs, zero_mul, integral_zero, le_refl]
  have he := (hg.edge e).resolve_left hs
  let w := g.left e
  refine F.reflected_nonneg g hg ((continuous_flux F g e).mul (continuous_mixed F u v))
    (evaluation (some (F.rep u)) / evaluation (some (F.rep v))) (F.pin w) (F.pin v)
    [(F.pin w, none), (F.pin u, none)] (c := 4) (by norm_num) fun z => ?_
  rw [flux_mirror he, mixed_mirror, flux_angles hf he, mixed_angles F z hu hv]
  change _ = 4 * (re (F.center z u / F.center z v) *
    (im (F.offset z w) * im (F.offset z v) *
      (re (F.offset z w) * (re (F.offset z u) * 1))))
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum
end
