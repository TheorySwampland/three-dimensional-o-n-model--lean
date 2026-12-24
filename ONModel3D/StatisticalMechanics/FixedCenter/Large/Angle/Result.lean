module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Offset
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Exponent
import Mathlib.Tactic

/-! The angle integration with growing cubes,
uniform-phase-diagram/center/angle.md, equation (1), in the range of
enlarge.md, lines 26–46. The curvature and the prediction are read on the
inner cubes and averaged over all positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang
open scoped Matrix

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

/-- The curvature and the prediction of a table on the inner cube at a site, per site. -/
def cubeForm (N : ℕ+) {i j : Fin N} (β : ℝ) (h : i ≠ j) (m d : ℕ) (hd : 1 ≤ d)
    (a : Site × Fin 3 → ℝ) (x : Site) : ℝ :=
  ((m:ℝ)^3)⁻¹ * (latticeCurvature (N := N) β i j (innerTable a m d x) +
    innerVector a m d x ⬝ᵥ (prediction N β h m d hd *ᵥ innerVector a m d x))

theorem refer_reading_form_le (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (h : i ≠ j)
    {m d : ℕ} (hm : 0 < m) (hd : 1 ≤ d) (hdm : d ≤ m) {a : Site × Fin 3 → ℝ} (ha : ∀ e, |a e| ≤ 1)
    {Λ : ℝ} (hΛ : 0 < Λ) (x : Site) :
    ((m:ℝ)^3)⁻¹ * refer N β m (reading β h m Λ (cubeTable a m x)) ≤
      cubeForm N β h m d hd a x + 33 * β * Real.sqrt (d / m) + 432 * β^2 * m^3 / Λ := by
  have h1 := refer_reading_le hβ hz hm h hd hdm (a := cubeTable a m x) (fun b => ha _) hΛ
  have h2 : refer N β m (fun ω => predict β h m
      (current i j β m (cut m d (cubeTable a m x))) ω ^ 2) =
      innerVector a m d x ⬝ᵥ (prediction N β h m d hd *ᵥ innerVector a m d x) := by
    rw [prediction_form]
    refine congrArg _ (funext fun ω => congrArg (· ^ 2) ?_)
    refine predict_current h hd _ _ (fun e => ?_) (fun q hq => ?_) ω
    · rw [cut, ite_eq_left (mem_inner.mp e.property)]
      rfl
    · rw [cut, ite_eq_right fun hc => hq (mem_inner.mpr hc)]
  rw [h2, ← latticeCurvature_inner a x hd] at h1
  have hm3 : (0:ℝ) < (m:ℝ)^3 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm3.le)
  refine h3.trans (le_of_eq ?_)
  rw [cubeForm]
  field_simp

/-- The pressure increase of a small imaginary table is at most its averaged
curvature and prediction on inner cubes, with an error of a positive power. -/
theorem torusGain_le (hw : WindowBound N β i j) (hq : RatioPositive N β i j) (h : i ≠ j)
    (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) {p ε : ℝ} (A : Admissible p ε) :
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ t, 0 < t → t ≤ t₀ →
      ∃ hd : 1 ≤ collar p ε t, collar p ε t ≤ width p t ∧
        (∀ v, v ⬝ᵥ (prediction N β h (width p t) (collar p ε t) hd *ᵥ v) ≤ β * (v ⬝ᵥ v)) ∧
        (prediction N β h (width p t) (collar p ε t) hd).trace ≤ C * (width p t * t ^ (-ε)) ∧
        ∀ (c : Covering) (r : ℕ) [NeZero r] (a : Site × Fin 3 → ℝ), (∀ e, |a e| ≤ 1) →
          Periodic r a → ∀ᶠ n in atTop,
            torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
              t^2 / 2 * Fintype.card (c.Cell n) * (((r:ℝ)^3)⁻¹ * (∑ θ : Fin 3 → ZMod r,
                cubeForm N β h (width p t) (collar p ε t) hd a (lift r θ)) + C * t ^ (ε / 2)) := by
  obtain ⟨C, hC, hw⟩ := hw
  obtain ⟨t₀, h0, h01, hs⟩ := A.exists_scale hβ.le hC
  let D := 4000000 * (β + 1)^3 + C * (16 * (3 * β + 1)^2) + 66 * β + 432 * β^2 + 1
  let C' := D + 900 * β^2
  have hD : 0 < D := by positivity
  refine ⟨C', t₀, by positivity, h0, h01, fun t ht htt => ?_⟩
  have ht1 : t ≤ 1 := htt.trans h01
  obtain ⟨s1, s2, s3⟩ := hs t ht htt
  obtain ⟨c1, c2, c3, c4⟩ := A.collar_bounds ht ht1 s1
  have hp : 0 ≤ p := by linarith [A.pos, A.side]
  obtain ⟨_, _, w3⟩ := width_bounds ht ht1 hp
  have hd : 1 ≤ collar p ε t := by omega
  have hm : 0 < width p t := by omega
  have hmr : (0:ℝ) < width p t := by linarith
  have pp (x : ℝ) : 0 < t ^ x := Real.rpow_pos_of_pos ht x
  refine ⟨hd, c2, prediction_le hβ hz hm h hd, ?_, ?_⟩
  · refine (prediction_trace_le hβ hz hm h c1).trans ?_
    calc 900 * β^2 * (width p t : ℝ)^2 / collar p ε t =
          900 * β^2 * ((width p t : ℝ)^2 / collar p ε t) := by ring
      _ ≤ 900 * β^2 * (width p t * t ^ (-ε)) := mul_le_mul_of_nonneg_left c4 (by positivity)
      _ ≤ C' * (width p t * t ^ (-ε)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hmr.le (pp _).le)
          simp only [C']
          linarith
  intro c r _ a ha hr
  let m := width p t
  let d := collar p ε t
  let Λ := t ^ (-ε) * (m:ℝ)^3
  have hm3 : (0:ℝ) < (m:ℝ)^3 := by positivity
  have hΛ : 0 < Λ := mul_pos (pp _) hm3
  have hx1 : 1 ≤ t ^ (-ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith [A.pos])
  have hA : 3 * β * (m:ℝ)^3 + Λ ≤ height β p ε t := by
    have : 3 * β * (m:ℝ)^3 ≤ 3 * β * (t ^ (-ε) * (m:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hm3.le hx1) (by positivity)
    simp only [height, Λ]
    linarith
  have hς1 : noise p ε t ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith [A.pos])
  have hκ1 : bias ε t ≤ 1 := Real.rpow_le_one ht.le ht1 (by linarith [A.pos])
  have hη : 0 < t^2 / 2 * t ^ ε := mul_pos (by positivity) (pp _)
  have hmain := gain_le_average h hβ hz hq (by omega : 2 ≤ m) ha hr c ht s2 hΛ.le hA (pp _) hς1
    (pp _) hκ1 s3 hw hη
  filter_upwards [hmain] with n hn
  refine hn.trans ?_
  have hT : (0:ℝ) ≤ Fintype.card (c.Cell n) := Nat.cast_nonneg _
  have hr3 : (0:ℝ) < (r:ℝ)^3 := by
    have : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    positivity
  have hcard : (Fintype.card (Fin 3 → ZMod r) : ℝ) = (r:ℝ)^3 := by simp [ZMod.card]
  have hform : ((m:ℝ)^3)⁻¹ * (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r,
      refer N β m (reading β h m Λ (cubeTable a m (lift r θ)))) ≤
      ((r:ℝ)^3)⁻¹ * (∑ θ : Fin 3 → ZMod r, cubeForm N β h m d hd a (lift r θ)) +
        (66 * β + 432 * β^2) * t ^ (ε / 2) := by
    have hq1 : Real.sqrt (d / m) ≤ 2 * t ^ (ε / 2) := by
      refine Real.sqrt_le_iff.mpr ⟨by have := pp (ε/2); positivity, c3.trans ?_⟩
      have : (2 * t ^ (ε / 2))^2 = 4 * t ^ ε := by
        rw [mul_pow, sq (t ^ _), ← Real.rpow_add ht]
        norm_num
      rw [this]
      linarith [pp ε]
    have hq2 : 432 * β^2 * (m:ℝ)^3 / Λ ≤ 432 * β^2 * t ^ (ε / 2) := by
      have he : 432 * β^2 * (m:ℝ)^3 / Λ = 432 * β^2 * t ^ ε := by
        simp only [Λ]
        rw [Real.rpow_neg ht.le]
        have := pp ε
        field_simp
        exact div_self hmr.ne'
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_le_one ht ht1 (by linarith [A.pos])) (by positivity)
    have hθ (θ : Fin 3 → ZMod r) : ((m:ℝ)^3)⁻¹ *
        refer N β m (reading β h m Λ (cubeTable a m (lift r θ))) ≤
        cubeForm N β h m d hd a (lift r θ) + (66 * β + 432 * β^2) * t ^ (ε / 2) := by
      have h1 := refer_reading_form_le hβ hz h hm hd c2 ha hΛ (lift r θ)
      have h2 := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 33 * β)
      linarith
    have hsum := Finset.sum_le_sum fun θ (_ : θ ∈ (Finset.univ : Finset (Fin 3 → ZMod r))) => hθ θ
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard] at hsum
    have h3 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hr3.le)
    rw [mul_add, inv_mul_cancel_left₀ hr3.ne'] at h3
    linarith [mul_left_comm ((m:ℝ)^3)⁻¹ ((r:ℝ)^3)⁻¹ (∑ θ : Fin 3 → ZMod r,
      refer N β m (reading β h m Λ (cubeTable a m (lift r θ))))]
  have e1 := A.angle_terms hβ.le ht ht1
  have e2 := mul_le_mul_of_nonneg_left (A.window_terms hβ.le ht ht1) hC.le
  have e3 := mul_le_mul_of_nonneg_left hform (by positivity : 0 ≤ t^2 / 2)
  have hexp : t ^ ε ≤ t ^ (ε / 2) := rpow_le_rpow_of_le_one ht ht1 (by linarith [A.pos])
  rw [mul_comm (t^2/2) (Fintype.card (c.Cell n) : ℝ), mul_assoc (Fintype.card (c.Cell n) : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ hT
  have e4 := mul_le_mul_of_nonneg_left hexp
    (by positivity : 0 ≤ t^2/2 * (4000000 * (β + 1)^3 + C * (16 * (3 * β + 1)^2) + 1))
  have e5 : 0 ≤ t^2 / 2 * (900 * β^2 * t ^ (ε / 2)) := by
    have := pp (ε / 2)
    positivity
  have e2' : C * windowError m (height β p ε t) (t^2/2) (noise p ε t) (bias ε t) ≤
      C * (t^2 / 2 * (16 * (3 * β + 1)^2 * t ^ ε)) := e2
  have e6 : 36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * (m:ℝ)^6 ≤
      t^2 / 2 * (4000000 * (β + 1)^3 * t ^ ε) := e1
  have e7 : C * windowError m (height β p ε t) (t^2/2) (t ^ (3/4 * p + ε))
      (t ^ ((2 + 2 * ε) * (125/126))) ≤ C * (t^2 / 2 * (16 * (3 * β + 1)^2 * t ^ ε)) := e2'
  simp only [C', D]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
