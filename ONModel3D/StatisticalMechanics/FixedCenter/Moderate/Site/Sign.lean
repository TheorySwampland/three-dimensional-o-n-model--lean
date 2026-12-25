module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Signed

/-! The signs of the field coordinate under fixed projections, moderate.md, section 4. The
slice law is unchanged by sign changes of the coordinate along the field. For fixed absolute
values the signs form an Ising ferromagnet in a nonnegative field, so a reading with the
sign of one coordinate has a nonnegative integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Sign (flip unit unit_eq flip_hidden flip_other blind_average Blind)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a b : Fin N} (hab : a ≠ b)
  (S : Finset I) (σ : I → Spin N)

/-- The reflection of the circle in the second axis. -/
def mirror (t : ℤˣ) (z : Circle) : Circle := if t = 1 then z else -1 * z⁻¹

theorem mirror_preserving (t : ℤˣ) : MeasurePreserving (mirror t) XY.uniform XY.uniform := by
  unfold mirror
  by_cases ht : t = 1
  · simp only [ht, ite_true]
    exact MeasurePreserving.id _
  · simp only [ht, ite_false]
    exact (measurePreserving_mul_left XY.uniform (-1)).comp (Measure.measurePreserving_inv _)

theorem re_mirror (t : ℤˣ) (z : Circle) : XY.re (mirror t z) = unit t * XY.re z := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp [mirror, XY.re, unit]

theorem im_mirror (t : ℤˣ) (z : Circle) : XY.im (mirror t z) = XY.im z := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> simp [mirror, XY.im]

theorem rotate_join (t : ℤˣ) (s : Spin N) (z : Circle) :
    rotateSpin (Large.Sign.isometry a t) (joinSpin hab (spinProj a b s, z)) =
      joinSpin hab (spinProj a b s, mirror t z) := by
  let σ : Unit → Spin N := fun _ => s
  refine Subtype.ext (PiLp.ext fun k => ?_)
  change Large.Sign.isometry a t (Large.Plane.place hab σ (fun _ => z) ()).val k =
    (Large.Plane.place hab σ (fun _ => mirror t z) ()).val k
  rw [Large.Sign.isometry_apply]
  split_ifs with hk
  · subst hk
    rw [Large.Plane.place_first, Large.Plane.place_first, re_mirror]
    ring
  · by_cases hb : k = b
    · subst hb
      rw [Large.Plane.place_second, Large.Plane.place_second, im_mirror]
    · rw [Large.Plane.place_other hab σ _ _ k hk hb, Large.Plane.place_other hab σ _ _ k hk hb]

omit [Fintype I] in
theorem site_mirror (i : I) (t : ℤˣ) : MeasurePreserving (rotateSpin (Large.Sign.isometry a t))
    (siteLaw hab S σ i) (siteLaw hab S σ i) := by
  by_cases hi : i ∈ S
  · simp only [siteLaw, hi, ite_true]
    have hj := (continuous_join hab (spinProj a b (σ i))).measurable.measurePreserving XY.uniform
    refine ⟨(rotateSpin (Large.Sign.isometry a t)).continuous.measurable, ?_⟩
    rw [Measure.map_map (rotateSpin (Large.Sign.isometry a t)).continuous.measurable hj.measurable]
    have he : rotateSpin (Large.Sign.isometry a t) ∘
        (fun x : Circle => joinSpin hab (spinProj a b (σ i), x)) =
          (fun x : Circle => joinSpin hab (spinProj a b (σ i), x)) ∘ mirror t :=
      funext fun z => rotate_join hab t (σ i) z
    rw [he]
    exact (hj.comp (mirror_preserving t)).map_eq
  · simp only [siteLaw, hi, ite_false]
    exact rotateSpin_measurePreserving _

theorem integral_flip (ε : I → ℤˣ) {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, F (flip a ε τ) ∂sliceLaw hab S σ = ∫ τ, F τ ∂sliceLaw hab S σ := by
  have h : MeasurePreserving (flip a ε) (sliceLaw hab S σ) (sliceLaw hab S σ) := by
    have he : flip (N := N) a ε = fun τ i => rotateSpin (Large.Sign.isometry a (ε i)) (τ i) :=
      funext fun τ => funext fun i => Large.Sign.flip_eq ε τ i
    rw [he]
    exact measurePreserving_pi _ _ fun i => site_mirror hab S σ i (ε i)
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm

theorem integral_average {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, Large.Sign.average a F τ ∂sliceLaw hab S σ = ∫ τ, F τ ∂sliceLaw hab S σ := by
  simp only [Large.Sign.average, integral_const_mul]
  rw [integral_finsetSum (f := fun (ε : I → ℤˣ) τ => F (flip a ε τ)) _
    fun ε _ => slice_integrable hab S σ (hF.comp (Large.Sign.continuous_flip ε))]
  simp only [integral_flip hab S σ _ hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ Large.Sign.card_pos.ne', one_mul]

variable {E : Type} [Fintype E] {u v : E → I} {J : E → ℝ} {h : I → ℝ} {U : (I → Spin N) → ℝ}

/-- The first Griffiths inequality for a reading with the sign of one coordinate. -/
theorem integral_signed_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hU : Blind a U)
    (hc : Continuous U) (l : I) {T : (I → Spin N) → ℝ} (hT : Continuous T)
    (hs : ∀ ε τ, T (flip a ε τ) = unit (ε l) * T τ) (hp : ∀ τ, 0 ≤ (τ l).val a → 0 ≤ T τ) :
    0 ≤ ∫ τ, T τ * Real.exp (Large.Plane.energy a u v J h U τ) ∂sliceLaw hab S σ := by
  let P := Large.Projection.act a u v J h (0 : Large.Projection.Poly I N)
  have he (τ : I → Spin N) : Real.exp (Large.Plane.energy a u v J h U τ) =
      Real.exp (U τ) * Real.exp (Large.Projection.ev P τ) := by
    rw [← Real.exp_add, Large.Projection.ev_act]
    congr 1
    simp only [Large.Plane.energy, Large.Projection.ev_zero, add_zero]
    ring
  let G (τ : I → Spin N) := T τ * (Real.exp (U τ) * Real.exp (Large.Projection.ev P τ))
  have hG : Continuous G := hT.mul (hc.rexp.mul (Large.Projection.continuous_ev P).rexp)
  simp only [he]
  change 0 ≤ ∫ τ, G τ ∂sliceLaw hab S σ
  rw [← integral_average hab S σ hG]
  refine integral_nonneg fun τ => ?_
  let δ : I → ℤˣ := fun i => if 0 ≤ (τ i).val a then 1 else -1
  have hδ (i : I) : 0 ≤ (flip a δ τ i).val a := by
    rw [flip_hidden]
    by_cases hi : 0 ≤ (τ i).val a
    · simp [δ, hi, unit]
    · have := (not_le.mp hi).le
      simp [δ, hi, unit, this]
  rw [← blind_average (a := a) G δ τ]
  let η := flip a δ τ
  change 0 ≤ Large.Sign.average a _ η
  refine mul_nonneg (inv_nonneg.mpr Large.Sign.card_pos.le) ?_
  have hf (ε : I → ℤˣ) : G (flip a ε η) =
      (T η * Real.exp (U η) *
        Real.exp (∑ e, J e * ∑ k ∈ Finset.univ.erase a, (η (u e)).val k * (η (v e)).val k)) *
        (unit (ε l) * Real.exp (∑ e, J e * ((η (u e)).val a * (η (v e)).val a) *
          (unit (ε (u e)) * unit (ε (v e))) + ∑ i, h i * (η i).val a * unit (ε i))) := by
    simp only [G]
    rw [hs, hU, Large.Radial.ev_flip, Real.exp_add]
    ring
  simp only [hf, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hp η (hδ l)) (Real.exp_pos _).le) (Real.exp_pos _).le)
    (Large.Radial.sum_sign_nonneg (fun e => mul_nonneg (hJ e) (mul_nonneg (hδ _) (hδ _)))
      (fun i => mul_nonneg (hh i) (hδ i)) l)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
