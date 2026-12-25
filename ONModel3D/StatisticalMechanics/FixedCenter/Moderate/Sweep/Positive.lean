module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PendantRead

/-! The magnetization of every spin of the pendant graph is positive when all
radii are positive, moderate.md, section 四. A charge with a positive coupling has a
positive mean, and the correlation inequality for two charges reaches the lattice spin
through its pendant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

section Charge

variable {I E : Type} [Fintype I] [Fintype E]

/-- The coupled charge has a positive mean, unless it is constant. -/
theorem fourier_pos (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) {e : E}
    (he : 0 < A e) (hq : ∃ x, XY.re (q e x) ≠ 1) : 0 < XY.fourier q A (q e) := by
  classical
  have := XY.uniform_probability
  let B := Function.update A e 0
  let W := XY.angleWeight q B 1
  let y (x : I → Circle) : ℝ := XY.re (q e x)
  have hy : Continuous y := XY.continuous_re.comp (map_continuous (q e))
  have hW : Continuous W := XY.continuous_angleWeight _ _ _
  have hB (k) : 0 ≤ B k := by
    by_cases hk : k = e
    · subst hk; simp [B]
    · simpa [B, hk] using hA k
  have hw (x : I → Circle) : XY.angleWeight q A 1 x = Real.exp (A e * y x) * W x := by
    simp only [W, XY.angleWeight, ← Real.exp_add, Pi.one_apply, mul_one]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← Finset.add_sum_erase _
      (fun k => B k * XY.re (q k x)) (Finset.mem_univ e)]
    simp only [B, Function.update_self, zero_mul, zero_add, y]
    exact congrArg _ (Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have hi {F : (I → Circle) → ℝ} (hF : Continuous F) : Integrable F (XY.product I) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  let Z : ℝ := ∫ x, W x ∂XY.product I
  have hZ : 0 < Z := XY.partition_pos q B 1
  let c : ℝ := (∫ x, y x * W x ∂XY.product I) / Z
  have hc : 0 ≤ c := by
    have h1 := XY.fourier_nonneg q hB (q e)
    rw [XY.fourier_eq, XY.angleAverage] at h1
    simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at h1
    exact h1
  have hcZ : ∫ x, (y x - c) * W x ∂XY.product I = 0 := by
    have i1 : Integrable (fun x => y x * W x) (XY.product I) := hi (hy.mul hW)
    have i2 : Integrable (fun x => c * W x) (XY.product I) := hi (continuous_const.mul hW)
    simp only [sub_mul]
    rw [integral_sub i1 i2, integral_const_mul]
    change _ - c * Z = 0
    rw [div_mul_cancel₀ _ hZ.ne', sub_self]
  let t := A e
  let P (x : I → Circle) : ℝ := (y x - c) * (Real.exp (t * y x) - Real.exp (t * c)) * W x
  have hP : Continuous P := ((hy.sub continuous_const).mul
    ((continuous_const.mul hy).rexp.sub continuous_const)).mul hW
  have hs (r : ℝ) (hr : r ≠ c) : 0 < (r - c) * (Real.exp (t * r) - Real.exp (t * c)) := by
    rcases hr.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h he)))
    · exact mul_pos (sub_pos.mpr h)
        (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h he)))
  have hP0 (x) : 0 ≤ P x := by
    refine mul_nonneg ?_ (Real.exp_pos _).le
    by_cases h : y x = c
    · simp [h]
    · exact (hs _ h).le
  have hx : ∃ x, y x ≠ c := by
    by_cases h : c = 1
    · obtain ⟨x, hx⟩ := hq
      exact ⟨x, fun h1 => hx (h1.trans h)⟩
    · refine ⟨1, fun h1 => h ?_⟩
      rw [← h1]
      simp [y, XY.re]
  obtain ⟨x, hx⟩ := hx
  have : (XY.product I).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : I => XY.uniform)
  have hpos : 0 < ∫ x, P x ∂XY.product I :=
    hP.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x) (.of_compactSpace _) hP0
      (mul_pos (hs _ hx) (Real.exp_pos _)).ne'
  have h2 : ∫ x, y x * XY.angleWeight q A 1 x ∂XY.product I =
      ∫ x, P x ∂XY.product I + c * ∫ x, XY.angleWeight q A 1 x ∂XY.product I +
        Real.exp (t * c) * ∫ x, (y x - c) * W x ∂XY.product I := by
    have hA' : Continuous (XY.angleWeight q A 1) := XY.continuous_angleWeight _ _ _
    have i1 : Integrable (fun x => c * XY.angleWeight q A 1 x) (XY.product I) :=
      hi (continuous_const.mul hA')
    have i2 : Integrable (fun x => Real.exp (t * c) * ((y x - c) * W x)) (XY.product I) :=
      hi (continuous_const.mul ((hy.sub continuous_const).mul hW))
    have i3 : Integrable (fun x => P x + c * XY.angleWeight q A 1 x) (XY.product I) :=
      (hi hP).add i1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi hP) i1,
      ← integral_add i3 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hw, P, t]
    ring
  have h3 : 0 < XY.partition q A 1 := XY.partition_pos q A 1
  rw [XY.fourier_eq, XY.angleAverage]
  refine div_pos ?_ h3
  have h4 : 0 ≤ c * ∫ x, XY.angleWeight q A 1 x ∂XY.product I := mul_nonneg hc h3.le
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]
  change 0 < ∫ x, y x * XY.angleWeight q A 1 x ∂XY.product I
  rw [h2, hcZ, mul_zero, add_zero]
  linarith only [hpos, h4]

/-- Two positive means give a positive mean of the product. -/
theorem fourier_mul_pos (q : E → XY.Charge I) {A : E → ℝ} (hA : ∀ e, 0 ≤ A e)
    {f r : XY.Charge I} (hf : 0 < XY.fourier q A f) (hr : 0 < XY.fourier q A r) :
    0 < XY.fourier q A (f * r) := by
  have h := XY.fourier_pair_le q hA f r
  have h1 := XY.fourier_nonneg q hA (f * r)
  refine h1.lt_of_ne fun h0 => ?_
  rw [← h0, zero_mul] at h
  exact absurd h (not_le.mpr (by positivity))

end Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {a b : Fin N}

theorem magnet_pos {β h : ℝ} (p : Site →+ T) (hβ : 0 ≤ β) (hh : 0 < h) (σ : Vertex T → Spin N)
    (hr : ∀ v, 0 < Large.Plane.radius a b (σ v)) (v : Vertex T) :
    0 < Large.Plane.magnet a b source (sink p) (strength β) (load h) σ v := by
  let q := Large.Plane.charge (source (T := T)) (sink p)
  let A := Large.Plane.coupling a b source (sink p) (strength β) (load h) σ
  have hA : ∀ k, 0 ≤ A k := Large.Plane.coupling_nonneg _ _
    (fun e => by rcases e with e | e; exacts [hβ, zero_le_one])
    (fun i => by rcases i with i | i; exacts [le_rfl, hh.le]) σ
  have hneg : XY.re (-1 : Circle) ≠ 1 := by
    simp only [XY.re, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
    norm_num
  have h1 (x : T) : 0 < XY.fourier q A (XY.evaluation (.inr x)) :=
    fourier_pos q hA (e := .inr (.inr x)) (mul_pos hh (hr _)) ⟨fun _ => -1, hneg⟩
  have h2 (x : T) : 0 < XY.fourier q A (XY.evaluation (.inl x) / XY.evaluation (.inr x)) :=
    fourier_pos q hA (e := .inl (.inr x)) (mul_pos one_pos (mul_pos (hr _) (hr _)))
      ⟨Sum.elim (fun _ => -1) fun _ => 1, by
        change XY.re (-1 / 1 : Circle) ≠ 1
        rwa [div_one]⟩
  refine mul_pos (hr v) ?_
  have h3 := Large.Plane.bracket_character (a := a) (b := b) (u := source) (v := sink p)
    (J := strength β) (h := load h) (XY.evaluation v) σ
  change Large.Plane.bracket a b source (sink p) (strength β) (load h) σ
    (fun x => XY.re (x v)) = _ at h3
  rw [h3]
  rcases v with x | x
  · have h4 := fourier_mul_pos q hA (h2 x) (h1 x)
    rwa [div_mul_cancel] at h4
  · exact h1 x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
