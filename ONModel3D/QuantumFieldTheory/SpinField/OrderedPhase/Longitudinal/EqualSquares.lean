module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DoubleOdd
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveSymmetry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The equal transverse squares of longitudinal-zero/short.md, lines 15–21.
Rotate the two odd axes through their bisector. The auxiliary factor
is transported along with both coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β c : ℝ} {x y z w : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F : Spin N → ℝ}

theorem oblique_equal_unit :
    (1 / Real.sqrt 2)^2 + (1 / Real.sqrt 2)^2 = (1 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem HasWave.equal_squares_rotate (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : c^2 + c^2 = 1) (hF : DegreeLE 2 F) (hb : ∀ s, |F s| ≤ 1)
    (hinv : ∀ u v s, F (doubleFlip y z u v s) = F s) :
    W ((F ∘ rotateSpin (oblique hyz hc)) * axisValue y ^ 2) =
      W ((F ∘ rotateSpin (oblique hyz hc)) * axisValue z ^ 2) := by
  let R := oblique hyz hc
  have hz := hw.double_odd hν hN hβ hxy hxz hyz hF hb hinv
  have hr := hw.zero_rotate hν (by omega) hβ R (oblique_other hyz hc hxy hxz)
    (degree_signReading y z hF) hz
  have hp (v : SpinSpace N) : 2 * (R v y * R v z) = (v y)^2 - (v z)^2 := by
    rw [oblique_first, oblique_second]
    linear_combination ((v y)^2 - (v z)^2) * hc
  have he : (F ∘ rotateSpin R) * axisValue y ^ 2 - (F ∘ rotateSpin R) * axisValue z ^ 2 =
      (2 : ℝ) • (signReading y z F ∘ rotateSpin R) := by
    funext s
    change F (rotateSpin R s) * (s.val y)^2 - F (rotateSpin R s) * (s.val z)^2 =
      2 * (R s.val y * R s.val z * F (rotateSpin R s))
    rw [← mul_assoc, hp]
    ring
  apply sub_eq_zero.mp
  rw [← map_sub, he, map_smul, hr, smul_zero]

theorem HasWave.equal_squares (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    W (axisValue y ^ 2) = W (axisValue z ^ 2) := by
  have h := hw.equal_squares_rotate hν hN hβ hxy hxz hyz oblique_equal_unit
    (DegreeLE.const 1) (fun _ => by simp) (fun _ _ _ => rfl)
  have he : (fun _ : Spin N => (1 : ℝ)) ∘ rotateSpin (oblique hyz oblique_equal_unit) = 1 := rfl
  simpa only [he, one_mul] using h

theorem HasWave.equal_mixed_squares (hw : HasWave (encode N) ν W) (hν : Face.IsMaximal β x ν)
    (hN : 4 ≤ N.val) (hβ : 0 < β) (hxy : x ≠ y) (_hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (k : ℕ) (hk : k ≤ 1) :
    W (axisValue x ^ k * axisValue z * axisValue y ^ 2) =
      W (axisValue x ^ k * axisValue z * axisValue w ^ 2) := by
  let G := axisValue x ^ k * axisValue z
  have hg : DegreeLE 2 G :=
    (((degree_axisValue x).pow k).mul (degree_axisValue z)).mono (by omega)
  have hb (s : Spin N) : |G s| ≤ 1 := by
    rw [show G s = axisValue x s ^ k * axisValue z s by rfl, abs_mul, abs_pow]
    have hx := pow_le_one₀ (abs_nonneg _) (abs_axisValue_le x s) (n := k)
    simpa only [one_mul] using mul_le_mul hx (abs_axisValue_le z s) (abs_nonneg _) zero_le_one
  have hinv (u v : Bool) (s : Spin N) : G (doubleFlip y w u v s) = G s := by
    simp only [G, Pi.mul_apply, Pi.pow_apply, axisValue, doubleFlip_other hxy hxw,
      doubleFlip_other hyz.symm hzw]
  have he : G ∘ rotateSpin (oblique hyw oblique_equal_unit) = G := by
    funext s
    change (oblique hyw oblique_equal_unit s.val x)^k * oblique hyw oblique_equal_unit s.val z =
      (s.val x)^k * s.val z
    rw [oblique_other hyw oblique_equal_unit hxy hxw,
      oblique_other hyw oblique_equal_unit hyz.symm hzw]
  have h := hw.equal_squares_rotate hν hN hβ hxy hxw hyw oblique_equal_unit hg hb hinv
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
