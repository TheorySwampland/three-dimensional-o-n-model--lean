module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Wave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Convex profiles. Their windows are nonnegative, with positive mass and potential, and
bounded below in a prescribed annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open intervalIntegral Set
open scoped ContDiff

variable {a b c d : ℝ}

/-- A smooth function which is positive in the interval `(a, b)` and zero elsewhere. -/
def bump (a b u : ℝ) : ℝ := expNegInvGlue (u-a) * expNegInvGlue (b-u)

theorem bump_smooth (a b : ℝ) : ContDiff ℝ ∞ (bump a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem bump_nonneg (a b u : ℝ) : 0 ≤ bump a b u :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_left {u : ℝ} (h : u ≤ a) : bump a b u = 0 := by
  rw [bump,expNegInvGlue.zero_of_nonpos (by linarith),zero_mul]

theorem bump_right {u : ℝ} (h : b ≤ u) : bump a b u = 0 := by
  rw [bump,expNegInvGlue.zero_of_nonpos (x := b-u) (by linarith),mul_zero]

theorem bump_pos {u : ℝ} (h1 : a < u) (h2 : u < b) : 0 < bump a b u :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

theorem bump_lower (h1 : a < c) (h2 : d < b) : ∃ m : ℝ, 0 < m ∧ ∀ u, c ≤ u → u ≤ d →
    m ≤ bump a b u :=
  ⟨expNegInvGlue (c-a) * expNegInvGlue (b-d),
    mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith)),
    fun u hc hd => mul_le_mul (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.monotone (by linarith)) (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)⟩

/-- A convex profile with a second derivative at least one in `[c, d]`. -/
structure Bulge (a b c d : ℝ) (φ : ℝ → ℝ) (A V : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  mass : 0 < A
  level : 0 < V
  left : ∀ u ≤ a, φ u = 0
  right : ∀ u, b ≤ u → φ u = A * u - V
  convex : ∀ u, 0 ≤ deriv (deriv φ) u
  below : ∀ u, c ≤ u → u ≤ d → 1 ≤ deriv (deriv φ) u
  outside : ∀ u, u ≤ a ∨ b ≤ u → deriv (deriv φ) u = 0

theorem primitive_deriv {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (fun u => ∫ s in (0:ℝ)..u, g s) = g := funext fun u =>
  (hg.integral_hasStrictDerivAt 0 u).hasDerivAt.deriv

theorem primitive_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun u => ∫ s in (0:ℝ)..u, g s :=
  contDiff_infty_iff_deriv.mpr ⟨fun u =>
    (hg.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt,
    by rwa [primitive_deriv hg.continuous]⟩

theorem primitive_left {g : ℝ → ℝ} (ha : 0 < a) (h : ∀ u ≤ a, g u = 0) {u : ℝ} (hu : u ≤ a) :
    ∫ s in (0:ℝ)..u, g s = 0 := by
  rw [integral_congr (g := fun _ => 0) fun s hs => h s ?_,integral_zero]
  exact hs.2.trans (max_le ha.le hu)

theorem exists_bulge (ha : 0 < a) (hc : a < c) (hd : c < d) (hb : d < b) :
    ∃ φ A V, Bulge a b c d φ A V := by
  obtain ⟨m,pm,hm⟩ := bump_lower hc hb
  let g : ℝ → ℝ := fun u => m⁻¹ * bump a b u
  have sg : ContDiff ℝ ∞ g := contDiff_const.mul (bump_smooth a b)
  have pg (u : ℝ) : 0 ≤ g u := mul_nonneg (inv_pos.mpr pm).le (bump_nonneg a b u)
  have lg (u : ℝ) (h1 : c ≤ u) (h2 : u ≤ d) : 1 ≤ g u := by
    have := mul_le_mul_of_nonneg_left (hm u h1 h2) (inv_pos.mpr pm).le
    rwa [inv_mul_cancel₀ pm.ne'] at this
  have zg (u : ℝ) (h : u ≤ a ∨ b ≤ u) : g u = 0 := by
    rcases h with h | h
    · simp [g,bump_left h]
    · simp [g,bump_right h]
  let G : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, g s
  have sG : ContDiff ℝ ∞ G := primitive_smooth sg
  have dG : deriv G = g := primitive_deriv sg.continuous
  let φ : ℝ → ℝ := fun u => ∫ s in (0:ℝ)..u, G s
  have sφ : ContDiff ℝ ∞ φ := primitive_smooth sG
  have dφ : deriv φ = G := primitive_deriv sG.continuous
  have ig (u v : ℝ) : IntervalIntegrable g MeasureTheory.volume u v :=
    sg.continuous.intervalIntegrable u v
  have iG (u v : ℝ) : IntervalIntegrable G MeasureTheory.volume u v :=
    sG.continuous.intervalIntegrable u v
  have aG (u v : ℝ) : G v = G u + ∫ s in u..v, g s :=
    (integral_add_adjacent_intervals (ig 0 u) (ig u v)).symm
  have aφ (u v : ℝ) : φ v = φ u + ∫ s in u..v, G s :=
    (integral_add_adjacent_intervals (iG 0 u) (iG u v)).symm
  have mG : Monotone G := monotone_of_deriv_nonneg (sG.differentiable (by simp)) fun u => by
    rw [dG]; exact pg u
  have zG (u : ℝ) (hu : u ≤ a) : G u = 0 := primitive_left ha (fun v hv => zg v (.inl hv)) hu
  have zφ (u : ℝ) (hu : u ≤ a) : φ u = 0 := primitive_left ha zG hu
  have cG (u : ℝ) (hu : b ≤ u) : G u = G b := by
    rw [aG b u,integral_congr (g := fun _ => 0) fun s hs => zg s (.inr ?_),integral_zero,add_zero]
    exact (le_min le_rfl hu).trans hs.1
  have hA : 0 < G b := by
    have h1 : d - c ≤ ∫ s in c..d, g s := by
      have := integral_mono_on hd.le (intervalIntegrable_const (c := (1:ℝ))) (ig c d)
        fun s hs => lg s hs.1 hs.2
      simpa using this
    have h2 := aG c d
    have h3 : 0 ≤ G c := by rw [← zG a le_rfl]; exact mG hc.le
    linarith [mG hb.le]
  have hV : φ b ≤ (b - a) * G b := by
    have h1 := integral_mono_on (hc.le.trans (hd.le.trans hb.le)) (iG a b)
      (intervalIntegrable_const (c := G b))
      fun s hs => mG hs.2
    rw [integral_const,smul_eq_mul] at h1
    rw [aφ a b,zφ a le_rfl,zero_add]
    exact h1
  refine ⟨φ,G b,b * G b - φ b,sφ,hA,?_,zφ,fun u hu => ?_,fun u => ?_,fun u h1 h2 => ?_,
    fun u hu => ?_⟩
  · have := mul_pos ha hA
    linarith
  · rw [aφ b u,integral_congr (g := fun _ => G b) fun s hs => cG s ((le_min le_rfl hu).trans hs.1),
      integral_const,smul_eq_mul]
    ring
  · rw [dφ,dG]; exact pg u
  · rw [dφ,dG]; exact lg u h1 h2
  · rw [dφ,dG]; exact zg u hu

variable {φ : ℝ → ℝ} {A V : ℝ}

theorem Bulge.smooth_wave (h : Bulge a b c d φ A V) (ha : 0 < a) (hb : 0 < b) :
    Smooth (wave φ) :=
  Smooth.inverse (φ := fun u => deriv (deriv φ) u * u^4)
    ((deriv_smooth (deriv_smooth h.smooth)).mul (contDiff_id.pow 4)) ha hb
    (fun u hu => by rw [h.outside u (.inl hu),zero_mul])
    fun u hu => by rw [h.outside u (.inr hu),zero_mul]

theorem Bulge.far (h : Bulge a b c d φ A V) (ha : 0 < a) {x : Space} (hx : wave φ x ≠ 0) :
    ‖x‖ ≤ a⁻¹ := by
  by_contra hn
  exact hx (by rw [wave,h.outside _ (.inl (inv_le_of_inv_le₀ ha (not_le.mp hn).le)),zero_mul])

theorem Bulge.profile (h : Bulge a b c d φ A V) (ha : 0 < a) (hb : b ≤ 1) : Profile φ A V :=
  ⟨h.smooth,⟨a,ha,h.left⟩,fun u hu => h.right u (hb.trans hu)⟩

theorem Bulge.nonneg (h : Bulge a b c d φ A V) (x : Space) : 0 ≤ wave φ x :=
  mul_nonneg (h.convex _) (by positivity)

/-- The window is bounded below in an annulus. -/
theorem Bulge.lower (h : Bulge a b c d φ A V) (hc : 0 < c) (hd : 0 < d) {x : Space}
    (h1 : d⁻¹ ≤ ‖x‖) (h2 : ‖x‖ ≤ c⁻¹) : c^4 ≤ wave φ x := by
  have h0 : 0 < ‖x‖ := (inv_pos.mpr hd).trans_le h1
  have h3 : c ≤ ‖x‖⁻¹ := (le_inv_comm₀ h0 hc).mp h2
  have h4 : ‖x‖⁻¹ ≤ d := inv_le_of_inv_le₀ hd h1
  have h5 := h.below _ h3 h4
  have h6 := pow_le_pow_left₀ hc.le h3 4
  unfold wave
  nlinarith [pow_pos hc 4]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
