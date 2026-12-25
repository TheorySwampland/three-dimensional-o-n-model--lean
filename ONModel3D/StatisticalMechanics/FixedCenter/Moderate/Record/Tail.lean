module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Prediction
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Scale

/-! The tail of the predicted magnetization of a lattice spin. The difference between the site
and its block is paid by the information of the record, the difference between the block
and the spatial mean is subgaussian, and the spatial mean has a small variance. See
research/critical-state/work/moderate.md, section 三, item 6. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Filter
open Domination (block)
variable {N : ℕ+} {a b : Fin N} (hab : a ≠ b) {β s h p : ℝ} {k : ℕ}

theorem sum_coin {T : Type} [Fintype T] [DecidableEq T] (p : ℝ) :
    ∑ ω : T → Bool, coin p ω = 1 := by
  have h := Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset Bool))
    fun _ x => if x = true then p else 1 - p
  rw [Fintype.piFinset_univ] at h
  refine h.symm.trans ?_
  simp

/-- A continuous reading of the prediction is integrable. -/
theorem integrable_adapted {I : Type} [Fintype I] [DecidableEq I] {H F : (I → Spin N) → ℝ}
    (hH : Continuous H) (hF : Continuous F) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {R : (I → Spin N) → Finset I} (hR : Levels R) :
    Integrable (fun σ => φ (look hab H F (R σ) σ)) (law H) := by
  have := law_probability (N := N) hH
  have hl (S : Finset I) := hφ.comp (continuous_look (S := S) hab hH hF)
  simp only [level_sum fun S σ => φ (look hab H F S σ)]
  refine integrable_finsetSum _ fun S _ => ?_
  obtain ⟨M, hM⟩ := exists_bound (hl S)
  exact Integrable.of_bound ((measurable_level hR S).mul (hl S).measurable).aestronglyMeasurable M
    (ae_of_all _ (abs_level_mul_le hM))

/-- The three contributions to a large deviation. -/
theorem indicator_le {u v w r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) :
    (if r ≤ |u + v + w| then (1 : ℝ) else 0) ≤ 4 / r ^ 2 * u ^ 2 +
      Real.exp (-(z * (r / 4))) * Real.exp (z * v) +
        Real.exp (-(z * (r / 4))) * Real.exp (-z * v) + 16 / r ^ 2 * w ^ 2 := by
  have h1 : 0 ≤ 4 / r ^ 2 * u ^ 2 := by positivity
  have h2 : 0 ≤ Real.exp (-(z * (r / 4))) * Real.exp (z * v) := by positivity
  have h3 : 0 ≤ Real.exp (-(z * (r / 4))) * Real.exp (-z * v) := by positivity
  have h4 : 0 ≤ 16 / r ^ 2 * w ^ 2 := by positivity
  split_ifs with h
  · by_cases hu : r / 2 ≤ |u|
    · have e1 := pow_le_pow_left₀ (by positivity) hu 2
      rw [sq_abs] at e1
      have e2 : 1 ≤ 4 / r ^ 2 * u ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith
      linarith
    by_cases hw : r / 4 ≤ |w|
    · have e1 := pow_le_pow_left₀ (by positivity) hw 2
      rw [sq_abs] at e1
      have e2 : 1 ≤ 16 / r ^ 2 * w ^ 2 := by
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith
      linarith
    have e3 : r / 4 ≤ |v| := by
      have := abs_add_three u v w
      linarith
    rw [← Real.exp_add, ← Real.exp_add] at *
    rcases le_abs.mp e3 with e4 | e4
    · have e5 := mul_le_mul_of_nonneg_left e4 hz
      have e6 := Real.one_le_exp (by linarith : 0 ≤ -(z * (r / 4)) + z * v)
      linarith
    · have e5 := mul_le_mul_of_nonneg_left e4 hz
      have e6 := Real.one_le_exp (by linarith : 0 ≤ -(z * (r / 4)) + -z * v)
      linarith
  · linarith

/-- The tail for one realization of the coins. -/
theorem tail_split {C : ℝ} (hC : 0 < C)
    (hν : Regular (lattice β a b k s h) (readings hab) C (ripple N k h)) {F : Spin N → ℝ}
    (hF : F ∈ readings hab) {R : (Vertex (DyadicTorus k) → Spin N) → Finset (Vertex (DyadicTorus k))}
    (hR : Adapted a b R) (hl : Levels R) {i : ℕ} (hi : i ≤ k + 2) (x : DyadicTorus k) {r z : ℝ}
    (hr : 0 < r) (hz : 0 ≤ z) :
    mean (dyadicAction β a b k s h) (fun σ => if r ≤ |look hab (dyadicAction β a b k s h)
        (fun σ => F (lower σ x)) (R σ) σ - ∫ ω, F (ω x) ∂lattice β a b k s h| then 1 else 0) ≤
      4 / r ^ 2 * mean (dyadicAction β a b k s h) (fun σ => look hab (dyadicAction β a b k s h)
        (fun σ => local_difference F (2 ^ i) x (lower σ)) (R σ) σ ^ 2) +
      2 * (Real.exp (-(z * (r / 4))) * Real.exp (C * (121 / (2:ℝ) ^ i) * z ^ 2)) +
      16 / r ^ 2 * ripple N k h := by
  have hH := continuous_dyadicAction β a b k s h
  set H := dyadicAction β a b k s h with hHd
  have := law_probability (N := N) hH
  have hc := continuous_reading hab hF
  set m := ∫ ω, F (ω x) ∂lattice β a b k s h with hm
  let A : (DyadicTorus k → Spin N) → ℝ := fun ω =>
    (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, F (ω y)
  let U : (DyadicTorus k → Spin N) → ℝ := local_difference F (2 ^ i) x
  let V : (DyadicTorus k → Spin N) → ℝ := fun ω => block (2 ^ i) (fun y => F (ω y)) x - A ω
  let W : (DyadicTorus k → Spin N) → ℝ := fun ω => A ω - m
  have hA : Continuous A := continuous_spatial hc
  have hU : Continuous U := continuous_difference hc _ x
  have hV : Continuous V := (continuous_block hc _ x).sub hA
  have hW : Continuous W := hA.sub continuous_const
  have cl {G : (DyadicTorus k → Spin N) → ℝ} (hG : Continuous G) :
      Continuous fun σ : Vertex (DyadicTorus k) → Spin N => G (lower σ) := hG.comp continuous_lower
  let P : ((DyadicTorus k → Spin N) → ℝ) → (Vertex (DyadicTorus k) → Spin N) → ℝ :=
    fun G σ => look hab H (fun σ => G (lower σ)) (R σ) σ
  have hsum (σ : Vertex (DyadicTorus k) → Spin N) :
      look hab H (fun σ => F (lower σ x)) (R σ) σ - m = P U σ + P V σ + P W σ := by
    have e1 := look_add (S := R σ) hab hH ((cl hU).add (cl hV)) (cl hW) σ
    have e2 := look_add (S := R σ) hab hH (cl hU) (cl hV) σ
    have e3 := look_add (S := R σ) hab hH (cl (continuous_site hc x)) (continuous_const (y := -m)) σ
    rw [look_const hab hH] at e3
    have e4 (τ : Vertex (DyadicTorus k) → Spin N) :
        U (lower τ) + V (lower τ) + W (lower τ) = F (lower τ x) + -m := by
      simp only [U, V, W, local_difference]
      ring
    simp only [P, ← e2]
    refine Eq.trans ?_ e1
    simp only [Pi.add_apply, e4]
    rw [e3, sub_eq_add_neg]
  simp only [hsum, mean_eq_integral]
  have i1 := integrable_adapted hab hH (cl hU) (continuous_pow 2) hl
  have i2 (z : ℝ) := integrable_adapted hab hH (cl hV) (continuous_const.mul continuous_id).rexp
    (φ := fun t => Real.exp (z * t)) hl
  have i3 := integrable_adapted hab hH (cl hW) (continuous_pow 2) hl
  have i4 := (i1.const_mul (4 / r ^ 2)).add ((i2 z).const_mul (Real.exp (-(z * (r / 4)))))
  have i5 := i4.add ((i2 (-z)).const_mul (Real.exp (-(z * (r / 4)))))
  have i6 := i5.add (i3.const_mul (16 / r ^ 2))
  have h1 := integral_mono_of_nonneg (μ := law H) (f := fun σ =>
    if r ≤ |P U σ + P V σ + P W σ| then (1 : ℝ) else 0)
      (ae_of_all _ fun σ => by simp only [Pi.zero_apply]; split_ifs <;> norm_num) i6
        (ae_of_all _ fun σ => indicator_le hr hz)
  refine h1.trans ?_
  have h2 := integral_add i5 (i3.const_mul (16 / r ^ 2))
  have h3 := integral_add i4 ((i2 (-z)).const_mul (Real.exp (-(z * (r / 4)))))
  have h4 := integral_add (i1.const_mul (4 / r ^ 2)) ((i2 z).const_mul (Real.exp (-(z * (r / 4)))))
  refine h2.le.trans ?_
  rw [integral_const_mul]
  refine (add_le_add (h3.le.trans (add_le_add h4.le le_rfl)) le_rfl).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have g1 (z : ℝ) : ∫ σ, Real.exp (z * P V σ) ∂law H ≤
      Real.exp (C * (121 / (2:ℝ) ^ i) * z ^ 2) := by
    have e1 : ConvexOn ℝ Set.univ fun t : ℝ => Real.exp (z * t) := by
      have e3 := convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ z)
      rw [Set.preimage_univ] at e3
      exact e3
    have e2 := mean_adapted_convex_le hab hH (cl hV) e1
      (continuous_const.mul continuous_id).rexp hR hl
    rw [mean_eq_integral] at e2
    refine e2.trans ?_
    have hEV : Continuous fun ω => Real.exp (z * V ω) := (hV.const_mul z).rexp
    exact (integral_lattice hEV).symm.trans_le (hν.table hC hF hi x z)
  have g2 : ∫ σ, P W σ ^ 2 ∂law H ≤ ripple N k h := by
    have e2 := mean_adapted_convex_le hab hH (cl hW) even_two.convexOn_pow (continuous_pow 2) hR hl
    rw [mean_eq_integral] at e2
    refine e2.trans ((integral_lattice (hW.pow 2)).symm.trans_le ?_)
    have e3 := hν.spatial F hF
    rw [← hν.mean_site hC hF x] at e3
    exact e3
  have g3 := g1 (-z)
  rw [neg_sq] at g3
  have h5 := mul_le_mul_of_nonneg_left (g1 z) (Real.exp_pos (-(z * (r / 4)))).le
  have h6 := mul_le_mul_of_nonneg_left g3 (Real.exp_pos (-(z * (r / 4)))).le
  have h7 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 16 / r ^ 2)
  have h8 : ∫ σ, P U σ ^ 2 ∂law H = ∫ σ, look hab H
    (fun σ => local_difference F (2 ^ i) x (lower σ)) (R σ) σ ^ 2 ∂law H := rfl
  rw [← h8]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
