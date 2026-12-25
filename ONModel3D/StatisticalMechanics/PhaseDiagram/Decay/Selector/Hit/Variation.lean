module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Density
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! A window in an open set which almost reads the Newton kernel of an outer point. The
defect of the reading is bounded by the energy of the test, with a constant which does not
depend on the window, plateau/hit.md, (1), the lower half of the capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space)
open Chain (newton)
open scoped Convolution

variable {W : Set Space} {f k k₀ σ : Space → ℝ} {x y : Space} {τ e r₀ : ℝ}

/-- A window of class `C ^ 2` in an open set. -/
structure IsWindow (W : Set Space) (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  inside : tsupport f ⊆ W

theorem IsWindow.compact (h : IsWindow W f) (hW : Bornology.IsBounded W) : HasCompactSupport f :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) (hW.subset h.inside)

theorem IsWindow.line (hf : IsWindow W f) (hk : IsWindow W k) (t : ℝ) :
    IsWindow W fun x => f x + t * k x := by
  refine ⟨hf.smooth.add (contDiff_const.mul hk.smooth), ?_⟩
  refine (tsupport_add (f := f) (g := fun x => t * k x)).trans (union_subset hf.inside ?_)
  exact (tsupport_mul_subset_right (f := fun _ => t) (g := k)).trans hk.inside

/-- The gain of a window. -/
def gain (k₀ f : Space → ℝ) : ℝ := 2 * pair f k₀ - pair f f

theorem gain_le (hW : Bornology.IsBounded W) (hk : ContDiff ℝ 2 k₀) (hkc : HasCompactSupport k₀)
    (hf : IsWindow W f) : gain k₀ f ≤ pair k₀ k₀ := by
  have := pair_le hf.smooth (hf.compact hW) hk hkc
  rw [gain]
  linarith

/-- An almost optimal window. -/
theorem exists_optimal (hW : Bornology.IsBounded W) (hk : ContDiff ℝ 2 k₀)
    (hkc : HasCompactSupport k₀) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : ∃ f, IsWindow W f ∧
      pair f f ≤ 4 * pair k₀ k₀ + 2 ∧
        ∀ k, IsWindow W k → (pair k k₀ - pair k f) ^ 2 ≤ τ ^ 2 * pair k k := by
  let G : Set ℝ := {s | ∃ f, IsWindow W f ∧ s = gain k₀ f}
  have h0 : IsWindow W fun _ => 0 := by
    refine ⟨contDiff_const, ?_⟩
    have : tsupport (fun _ : Space => (0:ℝ)) = ∅ := tsupport_eq_empty_iff.mpr rfl
    rw [this]
    exact empty_subset W
  have g0 : gain k₀ (fun _ => 0) = 0 := by simp [gain, pair]
  have hne : G.Nonempty := ⟨_, _, h0, rfl⟩
  have hbd : BddAbove G := ⟨pair k₀ k₀, by
    rintro s ⟨f, hf, rfl⟩
    exact gain_le hW hk hkc hf⟩
  obtain ⟨s, ⟨f, hf, rfl⟩, hs⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self (sSup G) (by positivity : 0 < τ ^ 2))
  have hfc := hf.compact hW
  have hmax (k : Space → ℝ) (hk' : IsWindow W k) : gain k₀ k ≤ gain k₀ f + τ ^ 2 := by
    have := le_csSup hbd ⟨k, hk', rfl⟩
    linarith
  refine ⟨f, hf, ?_, fun k hk' => ?_⟩
  · have h1 := hmax _ h0
    rw [g0, gain] at h1
    have h2 : ContDiff ℝ 2 fun x => f x + (-2) * k₀ x := hf.smooth.add (contDiff_const.mul hk)
    have h3 := pair_nonneg h2 (hfc.add hkc.mul_left)
    rw [pair_line hf.smooth.continuous hfc hk.continuous hkc] at h3
    nlinarith
  · have hkc' := hk'.compact hW
    have h1 (t : ℝ) : 0 ≤ pair k k * (t * t) + -(2 * (pair k k₀ - pair k f)) * t + τ ^ 2 := by
      have h2 := hmax _ (hf.line hk' t)
      rw [gain, gain, pair_line hf.smooth.continuous hfc hk'.smooth.continuous hkc',
        pair_comm (hf.line hk' t).smooth.continuous ((hf.line hk' t).compact hW) hk.continuous hkc] at h2
      have h3 : pair k₀ (fun x => f x + t * k x) = pair k₀ f + t * pair k₀ k := by
        simp only [pair, newton_line hf.smooth.continuous hfc hk'.smooth.continuous hkc']
        rw [← integral_const_mul, ← integral_add
          (integrable_pair hk.continuous hkc hf.smooth.continuous hfc)
            ((integrable_pair hk.continuous hkc hk'.smooth.continuous hkc').const_mul t)]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)
      rw [h3, pair_comm hk.continuous hkc hf.smooth.continuous hfc,
        pair_comm hk.continuous hkc hk'.smooth.continuous hkc',
        pair_comm hf.smooth.continuous hfc hk'.smooth.continuous hkc'] at h2
      nlinarith
    have h4 := discrim_le_zero h1
    rw [discrim] at h4
    nlinarith

/-- The defect of the averaged reading. -/
def defect (σ f : Space → ℝ) (y x : Space) : ℝ := newton σ (x - y) - newton (blur σ f) x

theorem newton_parity (h : ∀ z, σ (-z) = e * σ z) (x : Space) : newton σ (-x) = e * newton σ x := by
  rw [newton, ← integral_neg_eq_self, newton, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [h, show -x - -z = -(x - z) by abel, norm_neg]
  ring

/-- The defect is the reading of a translate of the density. -/
theorem defect_sq_le (hσ : ContDiff ℝ 2 σ) (hσc : HasCompactSupport σ) (he : e = 1 ∨ e = -1)
    (hp : ∀ z, σ (-z) = e * σ z) (hr : 0 < r₀) (hy : ∀ z ∈ W, 3 / 2 * r₀ < ‖z - y‖)
    (hf : IsWindow W f) (hfc : HasCompactSupport f)
    (hopt : ∀ k, IsWindow W k →
      (pair k (fun z => density r₀ (z - y)) - pair k f) ^ 2 ≤ τ ^ 2 * pair k k)
    (hx : tsupport (fun z => σ (z - x)) ⊆ W) : defect σ f y x ^ 2 ≤ τ ^ 2 * pair σ σ := by
  have hσx : IsWindow W fun z => σ (z - x) := ⟨hσ.comp (contDiff_id.sub contDiff_const), hx⟩
  have hσxc : HasCompactSupport fun z => σ (z - x) := hσc.comp_homeomorph (Homeomorph.subRight x)
  have h1 := hopt _ hσx
  rw [pair_translate] at h1
  have e1 : pair (fun z => σ (z - x)) (fun z => density r₀ (z - y)) = e * newton σ (x - y) := by
    rw [← newton_parity hp, neg_sub, ← newton_translate σ x y, pair, newton]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases h0 : σ (z - x) = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [newton_translate, newton_density hr (hy z (hx (subset_closure h0))), norm_sub_rev]
  have e2 : pair (fun z => σ (z - x)) f = e * newton (blur σ f) x := by
    rw [pair_comm hσx.smooth.continuous hσxc hf.smooth.continuous hfc, pair,
      newton_blur hσ.continuous hσc hf.smooth.continuous hfc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    rw [newton_translate, ← neg_sub x a, newton_parity hp]
    ring
  rw [e1, e2, ← mul_sub, mul_pow] at h1
  have h2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  rwa [h2, one_mul] at h1

theorem slope_translate (hσ : ContDiff ℝ 1 σ) (i : Fin 3) (x y : Space) :
    Newton.slope (fun x => σ (x - y)) i x = Newton.slope σ i (x - y) := by
  have h3 := (hσ.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have h4 : fderiv ℝ (fun x => σ (x - y)) x = fderiv ℝ σ (x - y) := h3.fderiv
  rw [Newton.slope, Newton.slope, h4]

theorem slope_blur (hσ : ContDiff ℝ 1 σ) (hσc : HasCompactSupport σ) (hf : Continuous f) (i : Fin 3) :
    Newton.slope (blur σ f) i = blur (Newton.slope σ i) f := by
  funext x
  have h1 := hσc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hσ
    (hf.locallyIntegrable (μ := (volume : Measure Space))) x
  have h2 := (hσc.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.mul ℝ ℝ).precompL Space)
    (hσ.continuous_fderiv one_ne_zero) (hf.locallyIntegrable (μ := (volume : Measure Space))) x
  rw [blur, Newton.slope, h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply h2,
    blur_apply]
  rfl

theorem contDiff_defect (hσ : ContDiff ℝ 2 σ) (hσc : HasCompactSupport σ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) : ContDiff ℝ 2 (defect σ f y) :=
  ((contDiff_newton (n := 2) hσ hσc).comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_newton (n := 2) (contDiff_blur (n := 2) hσ.continuous hf hfc) (compact_blur hσc hfc))

/-- The derivative of the defect is the defect of the derivative. -/
theorem slope_defect (hσ : ContDiff ℝ 2 σ) (hσc : HasCompactSupport σ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (i : Fin 3) (x : Space) :
    Newton.slope (defect σ f y) i x = defect (Newton.slope σ i) f y x := by
  have hσ1 : ContDiff ℝ 1 σ := hσ.of_le one_le_two
  have hN : ContDiff ℝ 1 (newton σ) := contDiff_newton (n := 1) hσ1 hσc
  have hB : ContDiff ℝ 1 (blur σ f) :=
    contDiff_blur (n := 1) hσ.continuous (hf.of_le one_le_two) hfc
  have hBc := compact_blur hσc hfc
  have hV : ContDiff ℝ 1 (newton (blur σ f)) := contDiff_newton (n := 1) hB hBc
  have h1 : fderiv ℝ (defect σ f y) x = fderiv ℝ (fun x => newton σ (x - y)) x -
      fderiv ℝ (newton (blur σ f)) x :=
    fderiv_fun_sub ((hN.comp (contDiff_id.sub contDiff_const)).differentiable one_ne_zero x)
      (hV.differentiable one_ne_zero x)
  have h2 : Newton.slope (defect σ f y) i x = Newton.slope (fun x => newton σ (x - y)) i x -
      Newton.slope (newton (blur σ f)) i x := by
    rw [Newton.slope, h1]
    rfl
  rw [h2, slope_translate hN, slope_newton hσ1 hσc, slope_newton hB hBc,
    slope_blur hσ1 hσc hf.continuous, defect]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
