module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Projection

/-! On constant tests, the moving dual equation determines each coefficient on the
range of the ordinary coboundary from coefficients of strictly lower degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Period.Mark.Shift (piece)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}

namespace Projection

variable (p : Projection z)

def coefficient (i : EnergyIndex v d) (a : Fin r →₀ ℕ) :
    Module.Dual ℝ (regular v.fixed) where
  toFun x := coeff a (p.row i (embed x))
  map_add' x y := by
    have h : (embed (x+y) : Series (Fin r) (regular v.fixed)) = embed x + embed y := by
      apply Series.ext
      intro b
      simp only [map_add, term_embed]
      split <;> simp
    rw [h, map_add, map_add]
  map_smul' c x := by
    have h : (embed (c • x) : Series (Fin r) (regular v.fixed)) = (C c : MvPowerSeries (Fin r) ℝ) • embed x := by
      apply Series.ext
      intro b
      simp only [term_C, term_embed]
      split <;> simp
    rw [h, map_smul, smul_eq_mul, coeff_C_mul, RingHom.id_apply, smul_eq_mul]

theorem coefficient_apply (i : EnergyIndex v d) (a : Fin r →₀ ℕ)
    (x : regular v.fixed) : p.coefficient i a x = coeff a (p.row i (embed x)) := rfl

theorem coefficient_zero (i : EnergyIndex v d) (x : regular v.fixed) :
    p.coefficient i 0 x = energyReadings he x i := by
  rw [coefficient_apply, coeff_zero_eq_constantCoeff_apply, p.base, initial]

private theorem row_eq (i : EnergyIndex v d) : p.row i = value (p.coefficient i) := by
  apply scalar_ext
  intro x
  apply MvPowerSeries.ext
  intro a
  rw [value_embed]
  rfl

theorem recurrence (i : EnergyIndex v d) (a : Fin r →₀ ℕ) (x : regular v.fixed) :
    p.coefficient i a (x - atEnergy d v x) =
      (∑ b ∈ (antidiagonal a).erase (a,0),
        p.coefficient i b.1 (piece (rescale s d) b.2 x)) -
      ∑ j, ∑ b ∈ (antidiagonal a).erase (0,a),
        coeff b.1 (z.increment i j) * p.coefficient j b.2 x := by
  have ht :
      coeff a (p.row i (rescale s d (embed x))) =
        ∑ b ∈ antidiagonal a, p.coefficient i b.1 (piece (rescale s d) b.2 x) := by
    conv_lhs => rw [p.row_eq i, value_coeff]
    rfl
  have hstart : piece (rescale s d) 0 x = atEnergy d v x := by
    change term 0 (rescale s d (embed x)) = _
    rw [start, initial]
  have hzero (j : EnergyIndex v d) : coeff 0 (z.increment i j) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, z.zero]
  have hm := congrArg (coeff a) (p.motion i (embed x))
  rw [ht, map_add, map_sum] at hm
  simp only [coeff_mul, ← coefficient_apply] at hm
  simp only [sum_erase_eq_sub (show (a,0) ∈ antidiagonal a by simp), hstart,
    sum_erase_eq_sub (show (0,a) ∈ antidiagonal a by simp), hzero, zero_mul, sub_zero, map_sub]
  linarith only [hm]

end Projection
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
