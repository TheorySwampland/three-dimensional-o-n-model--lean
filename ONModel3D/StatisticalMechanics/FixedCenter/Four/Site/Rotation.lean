module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Aligned
import Mathlib.Tactic

/-! For a pendant with one neighbour the second harmonic can be treated by
the two Ising sign coordinates after an eighth turn. Both sign changes
preserve the law with any fixed collection of projected readings. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory PhaseDiagram Moderate
open Moderate.Site (siteLaw sliceLaw continuous_join slice_integrable)
open Five.Harmonic (eighth)
open QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Sign (average flip)
open Large.Radial (slant)
open scoped ComplexConjugate

variable {N : ℕ+} {a b c : Fin N} (hab : a ≠ b)

def turn := rotateSpin (eighth hab)

theorem turn_first (t : Spin N) : (turn hab t).val a = slant * (t.val a + t.val b) := by
  change planeRotation hab (Real.pi / 4) t.val a = _
  rw [planeRotation_first, slant, Real.cos_pi_div_four, Real.sin_pi_div_four, mul_add]

theorem turn_other (hca : c ≠ a) (hcb : c ≠ b) (t : Spin N) :
    (turn hab t).val c = t.val c :=
  AngularCharge.planeRotation_other hab _ _ hca hcb

theorem turn_planar (t : Spin N) : Moderate.planar a b (turn hab t) = Moderate.planar a b t := by
  change planeRotation hab (Real.pi / 4) t.val a ^ 2 +
    planeRotation hab (Real.pi / 4) t.val b ^ 2 = _
  rw [planeRotation_first, planeRotation_second, Real.cos_pi_div_four, Real.sin_pi_div_four, Moderate.planar]
  linear_combination (t.val a ^ 2 + t.val b ^ 2) / 2 * Real.sq_sqrt zero_le_two

theorem turn_second (t : Spin N) :
    (turn hab t).val a ^ 2 - (turn hab t).val b ^ 2 = 2 * t.val a * t.val b :=
  Five.Harmonic.second_eighth hab t

private theorem spin_eq {t r : Spin N} (h : coord a b t = coord a b r)
    (ho : ∀ k, k ≠ a → k ≠ b → t.val k = r.val k) : t = r := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  by_cases ha : k = a
  · subst k
    simpa [coord] using congrArg Complex.re h
  by_cases hb : k = b
  · subst k
    simpa [coord] using congrArg Complex.im h
  exact ho k ha hb

theorem turn_join (u : Disc a b) (z : Circle) :
    turn hab (joinSpin hab (u, z)) =
      joinSpin hab (u, Circle.exp (-(Real.pi / 4)) * z) := by
  apply spin_eq (a := a) (b := b)
  · change coord a b (rotateSpin (planeRotation hab (Real.pi / 4)) _) = _
    rw [AngularCharge.coord_rotation, coord_joinSpin, coord_joinSpin, Circle.coe_mul, Circle.coe_exp]
    ring
  · intro k ha hb
    rw [turn_other hab ha hb, joinSpin_other hab _ _ _ ha hb, joinSpin_other hab _ _ _ ha hb]

private theorem flip_join (u : Disc a b) (z : Circle) :
    rotateSpin (Large.Sign.isometry b (-1)) (joinSpin hab (u, z)) =
      joinSpin hab (u, z⁻¹) := by
  apply spin_eq (a := a) (b := b)
  · have he (t : Spin N) :
        coord a b (rotateSpin (Large.Sign.isometry b (-1)) t) = conj (coord a b t) := by
      change (↑(Large.Sign.isometry b (-1) t.val a) : ℂ) +
        Complex.I * ↑(Large.Sign.isometry b (-1) t.val b) = _
      simp [Large.Sign.isometry_apply, hab, coord, Large.Sign.unit]
    rw [he, coord_joinSpin, coord_joinSpin, map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]
  · intro k ha hb
    change Large.Sign.isometry b (-1) _ k = _
    rw [Large.Sign.isometry_apply, ite_eq_right hb, joinSpin_other hab _ _ _ ha hb,
      joinSpin_other hab _ _ _ ha hb]

variable {I : Type} [DecidableEq I] (S : Finset I) (σ : I → Spin N)

private theorem site_invariant (i : I) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {f : Circle → Circle}
    (hf : MeasurePreserving f XY.uniform XY.uniform)
    (he : ∀ u z, rotateSpin U (joinSpin hab (u,z)) = joinSpin hab (u, f z)) :
    MeasurePreserving (rotateSpin U) (siteLaw hab S σ i) (siteLaw hab S σ i) := by
  by_cases hi : i ∈ S
  · rw [siteLaw, ite_eq_left hi]
    have hj := (continuous_join hab (spinProj a b (σ i))).measurable.measurePreserving XY.uniform
    refine ⟨(rotateSpin U).continuous.measurable, ?_⟩
    rw [Measure.map_map (rotateSpin U).continuous.measurable hj.measurable]
    have hcomp : rotateSpin U ∘ (fun z => joinSpin hab (spinProj a b (σ i),z)) =
        (fun z => joinSpin hab (spinProj a b (σ i),z)) ∘ f := funext fun z => he _ z
    rw [hcomp]
    exact (hj.comp hf).map_eq
  · rw [siteLaw, ite_eq_right hi]
    exact rotateSpin_measurePreserving _

theorem site_second (i : I) (t : ℤˣ) : MeasurePreserving (rotateSpin (Large.Sign.isometry b t))
    (siteLaw hab S σ i) (siteLaw hab S σ i) := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · refine site_invariant hab S σ i _ (MeasurePreserving.id _) fun u z => ?_
    refine Subtype.ext (PiLp.ext fun k => ?_)
    change Large.Sign.isometry b 1 _ k = _
    simp [Large.Sign.isometry_apply]
  · exact site_invariant hab S σ i _ (Measure.measurePreserving_inv _) (flip_join hab)

variable [Fintype I]

theorem integral_turn {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, F (fun i => turn hab (τ i)) ∂sliceLaw hab S σ = ∫ τ, F τ ∂sliceLaw hab S σ := by
  have h : MeasurePreserving (fun τ : I → Spin N => fun i => turn hab (τ i))
      (sliceLaw hab S σ) (sliceLaw hab S σ) :=
    measurePreserving_pi _ _ fun i => site_invariant hab S σ i (eighth hab)
      (measurePreserving_mul_left XY.uniform (Circle.exp (-(Real.pi / 4)))) (turn_join hab)
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm

theorem integral_second {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    ∫ τ, average b F τ ∂sliceLaw hab S σ = ∫ τ, F τ ∂sliceLaw hab S σ := by
  have he (ε : I → ℤˣ) : ∫ τ, F (flip b ε τ) ∂sliceLaw hab S σ = ∫ τ, F τ ∂sliceLaw hab S σ := by
    have h : MeasurePreserving (flip b ε) (sliceLaw hab S σ) (sliceLaw hab S σ) := by
      rw [show flip (N := N) b ε = fun τ i => rotateSpin (Large.Sign.isometry b (ε i)) (τ i)
        from funext fun τ => funext fun i => Large.Sign.flip_eq ε τ i]
      exact measurePreserving_pi _ _ fun i => site_second hab S σ i (ε i)
    conv_rhs => rw [← h.map_eq]
    exact (integral_map h.measurable.aemeasurable hF.aestronglyMeasurable).symm
  simp only [Large.Sign.average, integral_const_mul]
  rw [integral_finsetSum (f := fun (ε : I → ℤˣ) τ => F (flip b ε τ)) _
    fun ε _ => slice_integrable hab S σ (hF.comp (Large.Sign.continuous_flip ε))]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ Large.Sign.card_pos.ne', one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
