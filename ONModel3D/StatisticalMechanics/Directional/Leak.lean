module

public import ONModel3D.StatisticalMechanics.Directional.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One-site leakage for a noisy projected record, ising-ii/random.md,
lines 62–73, equation (6). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Cover

open MeasureTheory

variable {N : ℕ+} {δ β ε : ℝ}

theorem leak (C : Cover N δ) (a : Dir N) (i : ↥C.points) (he : 0 < ε) (he1 : ε < 1)
    (w : Spin N → ℝ) (hw : Continuous w) (hl : ∀ s, Real.exp (-(6*β)) ≤ w s)
    (hu : ∀ s, w s ≤ Real.exp (6*β)) :
    let q := C.q (dir a) i
    let F := fun s => w s * ((1-ε) * q s + ε / Fintype.card ↥C.points)
    (∫ s in {s | q s = 0}, F s ∂sphereLaw N) ≤
      (Real.exp (12*β) * ε / ((Fintype.card ↥C.points : ℝ) * (1-ε) * C.minMass)) *
        (∫ s, F s ∂sphereLaw N) := by
  intro q F
  let m : ℝ := Fintype.card ↥C.points
  have hm : 0 < m := C.card_pos
  have hp := C.minMass_pos
  have hd := sub_pos.mpr he1
  have hq : Continuous q := C.continuous _ _
  have hi : Integrable F (sphereLaw N) :=
    (hw.mul ((continuous_const.mul hq).add continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hlo : Real.exp (-(6*β)) * (1-ε) * C.minMass ≤ ∫ s, F s ∂sphereLaw N := by
    refine (mul_le_mul_of_nonneg_left (C.minMass_le a i)
      (mul_nonneg (Real.exp_pos _).le hd.le)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ((hq.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
      hi fun s => ?_
    rw [mul_assoc]
    exact mul_le_mul (hl s) (le_add_of_nonneg_right (div_nonneg he.le hm.le))
      (mul_nonneg hd.le (C.nonneg _ _ _)) ((Real.exp_pos _).le.trans (hl s))
  calc
    _ ≤ ∫ _ in {s | q s = 0}, Real.exp (6*β) * (ε/m) ∂sphereLaw N := by
      refine setIntegral_mono_on hi.integrableOn (integrable_const _)
        (measurableSet_eq_fun hq.measurable measurable_const) fun s hs => ?_
      change q s = 0 at hs
      simp only [F, hs, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (hu s) (div_nonneg he.le hm.le)
    _ ≤ ∫ _ : Spin N, Real.exp (6*β) * (ε/m) ∂sphereLaw N :=
      setIntegral_le_integral (integrable_const _) (ae_of_all _ fun _ => by positivity)
    _ = Real.exp (12*β) * ε / (m * (1-ε) * C.minMass) *
        (Real.exp (-(6*β)) * (1-ε) * C.minMass) := by
      rw [integral_const, probReal_univ, one_smul,
        show Real.exp (6*β) = Real.exp (12*β) * Real.exp (-(6*β)) by
          rw [← Real.exp_add]; congr 1; ring]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Cover
end
