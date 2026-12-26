module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Lift
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Return
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Distance

/-! Moving one position changes every incident Gaussian mean by at most
16β/C, while the center displacement is bounded by three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice

open Finset Four.Stream
open scoped InnerProductSpace

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {C δ : ℝ} (G : Graph N V E)

theorem fixed_spin (C δ θ : ℝ) (neg : Bool) (j : Spot.Site V E) (q : Base N V E)
    {i : V} (hi : Sum.inl i ≠ j) :
    (Spot.move G C δ θ neg j q).1 i = q.1 i := by
  cases j with
  | inl v => exact ite_eq_right (show i ≠ v from fun he => hi (congrArg Sum.inl he))
  | inr e => rfl

theorem fixed_center (C δ θ : ℝ) (neg : Bool) (j : Spot.Site V E) (q : Base N V E)
    {l : Center E} (hl : Sum.inr l.1 ≠ j) :
    (Spot.move G C δ θ neg j q).2 l = q.2 l := by
  cases j with
  | inl v => rfl
  | inr e =>
    have he : l.1 ≠ e := fun h => hl (congrArg Sum.inr h)
    simp [Spot.move, Spot.row, Spot.single, he]

theorem coord_sub (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C) (i : V) (p : Bool) :
    ‖G.A (Spot.move G C δ θ neg j q).1 i p - G.A q.1 i p‖ ≤ 8/C := by
  by_cases hi : Sum.inl i = j
  · subst j
    have hx := Spot.small G h.one (.inl i) hr
    change ‖G.A (Rotation.turn G θ q).1 i true‖ ≤ 1/C * 1 at hx
    rw [mul_one] at hx
    simp only [Spot.move, Prod.map_fst, Graph.A, Spot.single, ite_true]
    cases p
    · exact Push.undo_second_sub G.axes h.pos h.half h.one h.small θ neg (q.1 i) hx
    · exact Push.undo_first_sub G.axes h.pos h.half h.one h.small θ neg (q.1 i) hx
  simp only [Graph.A, fixed_spin G C δ θ neg j q hi, sub_self, norm_zero]
  exact div_nonneg (by norm_num) (zero_le_one.trans h.one)

theorem mean_sub (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C) (l : Center E) :
    ‖G.μ (Spot.move G C δ θ neg j q).1 l - G.μ q.1 l‖ * C ≤ 16*G.β := by
  have hc : 0 < C := zero_lt_one.trans_le h.one
  rw [Graph.μ, Graph.μ, ← mul_sub, add_sub_add_comm, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos G.pos]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (coord_sub G h θ neg j q hr _ _)
      (coord_sub G h θ neg j q hr _ _))) G.pos.le) hc.le).trans_eq ?_
  field_simp
  ring

theorem center_sub (h : Spot.Allow C δ) (θ : ℝ) (neg : Bool)
    (j : Spot.Site V E) (q : Base N V E)
    (hr : Spot.level G C j (Rotation.turn G θ q) ≤ Spot.size C) (l : Center E)
    (hb : Fill.InBall C q.2 l.1) :
    ‖(Spot.move G C δ θ neg j q).2 l - q.2 l‖ ≤ 3 := by
  by_cases hl : Sum.inr l.1 = j
  · subst j
    have hx := Spot.small G h.one (.inr l.1) hr
    change ‖Disc.rotate θ (fun p => q.2 (l.1,p)) true‖ ≤ 1/C * C at hx
    rw [div_mul_cancel₀ _ (zero_lt_one.trans_le h.one).ne'] at hx
    simp only [Spot.move, Prod.map_snd, Spot.row, Spot.single, ite_true]
    exact Disc.close_lift h.one h.pos h.half h.small θ neg (fun p => q.2 (l.1,p)) hb hx l.2
  rw [fixed_center G C δ θ neg j q hl, sub_self, norm_zero]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.BasePrice
end
