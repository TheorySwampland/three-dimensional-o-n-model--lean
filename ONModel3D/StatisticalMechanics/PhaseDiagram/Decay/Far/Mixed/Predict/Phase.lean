module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Predict.Weight

/-! Rotation of the bound for real traceless readings. The test for a perpendicular
component is split continuously between the perpendicular axis and a diagonal
axis. No integrated bound on the magnitude of the unconditioned far field is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- A real test is controlled by the real part of `X`. -/
def RealBound (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ)
    (X Y : SpinConfiguration N → ℂ) (A : ℝ) : Prop :=
  ∀ G : SpinConfiguration N → ℝ, Continuous G →
    (∀ σ τ, Set.EqOn σ τ (box r : Set Site) → G σ = G τ) →
    (∀ σ, |G σ| ≤ min 1 |(X σ).re|) →
      |∫ σ, G σ * (Y σ).re ∂ν.toMeasure| ≤ A

/-- Charge two under internal rotations. -/
def ChargeTwo (hij : i ≠ j) (X : SpinConfiguration N → ℂ) : Prop :=
  ∀ (t : ℝ) σ, X (turn hij t σ) = Complex.exp (↑(-t) * Complex.I) ^ 2 * X σ

variable {r : ℕ} {X Y : SpinConfiguration N → ℂ} {G : SpinConfiguration N → ℝ} {A : ℝ}

theorem phase_turn {hij : i ≠ j} (hx : ChargeTwo hij X) (z : ℂ) (σ : SpinConfiguration N) :
    (z * X (turn hij (z.arg / 2) σ)).re = ‖z‖ * (X σ).re := by
  rw [hx, ← mul_assoc, ← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) *
      (↑(-(z.arg / 2)) * Complex.I) = -(↑z.arg * Complex.I) by push_cast; ring,
    Complex.exp_neg, ← Complex.re_ofReal_mul]
  congr 2
  exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mpr (Complex.norm_mul_exp_arg_mul_I z).symm

theorem continuous_fix (hij : i ≠ j) (t : ℝ) : Continuous (turn hij t) := by
  have hc : Continuous fun σ : SpinConfiguration N => (σ, t) := continuous_id.prodMk continuous_const
  have hh := (continuous_turn hij).comp hc
  exact hh

theorem turn_local (hij : i ≠ j) (t : ℝ) {σ τ : SpinConfiguration N}
    (hs : Set.EqOn σ τ (box r : Set Site)) : Set.EqOn (turn hij t σ) (turn hij t τ) (box r : Set Site) := by
  intro x hx
  refine Subtype.ext (PiLp.ext fun k => ?_)
  rw [turn_apply, turn_apply, hs hx]

theorem rotate_bound {hij : i ≠ j} (hx : ChargeTwo hij X) (z : ℂ) (hz : ‖z‖ ≤ 2)
    (hle : ∀ σ, |G σ| ≤ min 1 |(z * X σ).re|) (σ : SpinConfiguration N) :
    |G (turn hij (z.arg / 2) σ) / 2| ≤ min 1 |(X σ).re| := by
  obtain ⟨h2, h3⟩ := le_min_iff.mp (hle (turn hij (z.arg / 2) σ))
  rw [phase_turn hx, abs_mul, abs_of_nonneg (norm_nonneg z)] at h3
  rw [abs_div, abs_two]
  exact le_min (by linarith)
    ((div_le_iff₀ two_pos).mpr (h3.trans ((mul_le_mul_of_nonneg_right hz
      (abs_nonneg _)).trans_eq (mul_comm _ _))))

theorem RealBound.rotate (hb : RealBound ν r X Y A)
    (h : BoundaryState β ν) {hij : i ≠ j} (hx : ChargeTwo hij X) (hy : ChargeTwo hij Y)
    (hY : Continuous Y) {z : ℂ} (hz : ‖z‖ ≤ 2)
    (hG : Continuous G) (hl : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → G σ = G τ)
    (hle : ∀ σ, |G σ| ≤ min 1 |(z * X σ).re|) :
    |∫ σ, G σ * (z * Y σ).re ∂ν.toMeasure| ≤ 4 * A := by
  let T : SpinConfiguration N → SpinConfiguration N := turn hij (z.arg / 2)
  have ht : Continuous T := continuous_fix hij (z.arg / 2)
  let F (σ) := G (T σ) / 2
  have hf : Continuous F := (hG.comp ht).div_const _
  have h1 : |∫ σ, F σ * (Y σ).re ∂ν.toMeasure| ≤ A := by
    exact hb F hf (fun σ τ he => congrArg (· / 2) (hl _ _ (turn_local hij _ he)))
      (rotate_bound hx z hz hle)
  have h2 : ∫ σ, G σ * (z * Y σ).re ∂ν.toMeasure =
      2 * ‖z‖ * ∫ σ, F σ * (Y σ).re ∂ν.toMeasure := by
    rw [← Growth.integral_preserving (turn_preserving h hij (z.arg / 2))
      (F := fun σ => G σ * (z * Y σ).re)
      (hG.mul (Complex.continuous_re.comp (continuous_const.mul hY))), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [phase_turn hy, F, T]
    ring
  rw [h2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖z‖)]
  exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)

/-- Truncate `x` at the absolute size of the perpendicular component. -/
def clip (x b : ℝ) := max (-|b|) (min x |b|)

theorem clip_bounds {x a b : ℝ} (hx : |x| ≤ min 1 |a|) :
    |clip x b| ≤ min 1 |b| ∧ |x - clip x b| ≤ min 1 |a| ∧ |x - clip x b| ≤ min 1 |a + b| := by
  have h1 := abs_nonneg b
  have h2 := (le_min_iff.mp hx).1
  have h3 := (le_min_iff.mp hx).2
  have h4 := abs_sub_abs_le_abs_sub a (-b)
  rw [abs_neg, sub_neg_eq_add] at h4
  have h5 := abs_nonneg (a + b)
  have h6 := abs_nonneg a
  unfold clip
  rcases le_total x |b| with h | h
  · rw [min_eq_left h]
    rcases le_total (-|b|) x with hm | hm
    · rw [max_eq_right hm, sub_self, abs_zero]
      exact ⟨le_min h2 (abs_le.mpr ⟨hm, h⟩), le_min zero_le_one h6, le_min zero_le_one h5⟩
    · rw [max_eq_left hm, abs_neg, abs_abs, abs_of_nonpos (by linarith : x - -|b| ≤ 0)]
      rw [abs_of_nonpos (by linarith : x ≤ 0)] at h2 h3
      simp only [le_min_iff]
      constructor <;> constructor <;> first | linarith | constructor <;> linarith
  · rw [min_eq_right h, max_eq_right (by linarith : -|b| ≤ |b|), abs_abs,
      abs_of_nonneg (by linarith : 0 ≤ x - |b|)]
    rw [abs_of_nonneg (by linarith : 0 ≤ x)] at h2 h3
    simp only [le_min_iff]
    constructor <;> constructor <;> first | linarith | constructor <;> linarith

theorem RealBound.imaginary (hb : RealBound ν r X Y A)
    (h : BoundaryState β ν) {hij : i ≠ j} (hx : ChargeTwo hij X) (hy : ChargeTwo hij Y)
    (hX : Continuous X) (hY : Continuous Y)
    (hxloc : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → X σ = X τ)
    (hG : Continuous G) (hl : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → G σ = G τ)
    (hle : ∀ σ, |G σ| ≤ min 1 |(X σ).re|) :
    |∫ σ, G σ * (Y σ).im ∂ν.toMeasure| ≤ 9 * A := by
  let F (σ) := clip (G σ) (X σ).im
  let D (σ) := G σ - F σ
  have hF : Continuous F := ((Complex.continuous_im.comp hX).abs.neg).max
    (hG.min (Complex.continuous_im.comp hX).abs)
  have hD : Continuous D := hG.sub hF
  have hfl (σ τ : SpinConfiguration N) (hs : Set.EqOn σ τ (box r : Set Site)) : F σ = F τ := by
    simp only [F, hl σ τ hs, hxloc σ τ hs]
  have hdl (σ τ : SpinConfiguration N) (hs : Set.EqOn σ τ (box r : Set Site)) : D σ = D τ := by
    rw [show D σ = G σ - F σ from rfl, hl _ _ hs, hfl _ _ hs]
  have cb (σ) := clip_bounds (b := (X σ).im) (hle σ)
  have e1 (z : ℂ) : (-Complex.I * z).re = z.im := by simp
  have e2 (z : ℂ) : ((1 - Complex.I) * z).re = z.re + z.im := by
    rw [sub_mul, one_mul, Complex.sub_re, Complex.I_mul_re, sub_neg_eq_add]
  have h1 := hb.rotate h hx hy hY (z := -Complex.I) (by simp) hF hfl fun σ => by
    rw [e1]; exact (cb σ).1
  have hn : ‖1 - Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have h2 := hb.rotate h hx hy hY hn hD hdl fun σ => by rw [e2]; exact (cb σ).2.2
  have h3 := hb D hD hdl fun σ => (cb σ).2.1
  simp only [e1] at h1
  simp only [e2] at h2
  have hi {f : SpinConfiguration N → ℝ} (hf : Continuous f) : Integrable f ν.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have ci := Complex.continuous_im.comp hY
  have cr := Complex.continuous_re.comp hY
  have e : ∫ σ, G σ * (Y σ).im ∂ν.toMeasure =
      ∫ σ, F σ * (Y σ).im ∂ν.toMeasure +
      ∫ σ, D σ * ((Y σ).re + (Y σ).im) ∂ν.toMeasure -
      ∫ σ, D σ * (Y σ).re ∂ν.toMeasure := by
    have i1 : Integrable (fun σ => F σ * (Y σ).im) ν.toMeasure := hi (hF.mul ci)
    have i2 : Integrable (fun σ => D σ * ((Y σ).re + (Y σ).im)) ν.toMeasure := hi (hD.mul (cr.add ci))
    have i3 : Integrable (fun σ => D σ * (Y σ).re) ν.toMeasure := hi (hD.mul cr)
    rw [← integral_add i1 i2, ← integral_sub (i1.fun_add i2) i3]
    exact integral_congr_ae (.of_forall fun σ => by simp only [D]; ring)
  rw [e]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq
    (by ring))

/-- A complex bounded observable and the complex pair of equal signs. -/
theorem RealBound.product (hb : RealBound ν r X Y A)
    (h : BoundaryState β ν) {hij : i ≠ j} (hx : ChargeTwo hij X) (hy : ChargeTwo hij Y)
    (hX : Continuous X) (hY : Continuous Y)
    (hxloc : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → X σ = X τ)
    {F : SpinConfiguration N → ℂ} {L : ℝ} (hL : 0 < L) (hF : Continuous F)
    (hl : ∀ σ τ, Set.EqOn σ τ (box r : Set Site) → F σ = F τ)
    (hle : ∀ σ, ‖F σ‖ ≤ L * min 1 |(X σ).re|) :
    |∫ σ, (F σ * Y σ).re ∂ν.toMeasure| ≤ 10 * L * A := by
  let R (σ) := (F σ).re / L
  let I (σ) := (F σ).im / L
  have cR : Continuous R := (Complex.continuous_re.comp hF).div_const _
  have cI : Continuous I := (Complex.continuous_im.comp hF).div_const _
  have bd (σ) {x : ℝ} (hx : |x| ≤ ‖F σ‖) : |x / L| ≤ min 1 |(X σ).re| := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm]
    exact hx.trans (hle σ)
  have h1 := hb R cR (fun σ τ he => by simp only [R, hl σ τ he]) fun σ =>
    bd σ (Complex.abs_re_le_norm _)
  have h2 := hb.imaginary h hx hy hX hY hxloc cI (fun σ τ he => by simp only [I, hl σ τ he])
    fun σ => bd σ (Complex.abs_im_le_norm _)
  have i1 : Integrable (fun σ => R σ * (Y σ).re) ν.toMeasure :=
    (cR.mul (Complex.continuous_re.comp hY)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have i2 : Integrable (fun σ => I σ * (Y σ).im) ν.toMeasure :=
    (cI.mul (Complex.continuous_im.comp hY)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e : ∫ σ, (F σ * Y σ).re ∂ν.toMeasure =
      L * (∫ σ, R σ * (Y σ).re ∂ν.toMeasure - ∫ σ, I σ * (Y σ).im ∂ν.toMeasure) := by
    rw [← integral_sub i1 i2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [R, I, Complex.mul_re]
    field_simp
  rw [e, abs_mul, abs_of_pos hL]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hL.le).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
