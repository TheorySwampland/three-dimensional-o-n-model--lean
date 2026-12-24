module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Action
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The derivative of the exponent of a finite graph in one spin along a unit
axis, and the average of the weight over the signs on this axis. The averaged
weight is the Ising partition function times the weight of the other components,
continuity/scalar-variance/transport.md, sections 1 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory
open LeeYang (prior mean)
open FixedCenter.Large.Response (scale slope continuous_scale)
open FixedCenter.Large.Wick (signed energy path hasDerivAt_energy hasDerivAt_update_apply)
open scoped InnerProductSpace ContDiff

variable {V : Type*} [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {H : V → SpinSpace N}
  {p y v : SpinSpace N}

/-- Move the vector at one site along `v`. -/
def shift (x : V → SpinSpace N) (i : V) (v : SpinSpace N) (s : ℝ) : V → SpinSpace N :=
  x + Pi.single i (s • v)

theorem shift_zero (x : V → SpinSpace N) (i : V) (v : SpinSpace N) : shift x i v 0 = x := by
  simp [shift]

theorem along_shift (hp : ‖p‖ = 1) (x : V → SpinSpace N) (i : V) (s : ℝ) :
    along p (shift x i p s) = update (along p x) i (along p x i + s) := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [along, shift, inner_add_right, real_inner_smul_right, hp]
  · simp [along, shift, hk]

theorem drop_shift (hp : ‖p‖ = 1) (x : V → SpinSpace N) (i : V) (s : ℝ) :
    drop p (shift x i p s) = drop p x := by
  funext k
  have h := congrFun (along_shift hp x i s) k
  by_cases hk : k = i
  · subst hk
    simp only [along, update_self] at h
    rw [drop, h]
    simp only [shift, Pi.add_apply, Pi.single_eq_same, drop, add_smul]
    abel
  · rw [update_of_ne hk] at h
    simp only [along] at h
    rw [drop, h]
    simp [shift, hk, drop]

variable [Fintype V]

theorem slope_of_shift {g : (V → SpinSpace N) → ℝ} (hg : ContDiff ℝ 1 g) {x : V → SpinSpace N}
    {i : V} {c : ℝ} (h : HasDerivAt (fun s => g (shift x i v s)) c 0) : slope g x i v = c := by
  have h1 : HasDerivAt (shift x i v) (Pi.single i v) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (ContinuousLinearMap.single ℝ (fun _ : V => SpinSpace N) i)
        (s • v)) (ContinuousLinearMap.single ℝ (fun _ : V => SpinSpace N) i v) 0 := by
      have h3 := (hasDerivAt_id' (0:ℝ)).smul_const v
      rw [one_smul] at h3
      exact (ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt 0 h3
    exact h2.const_add x
  have h4 := ((hg.differentiable one_ne_zero).differentiableAt
    (x := shift x i v 0)).hasFDerivAt.comp_hasDerivAt 0 h1
  rw [shift_zero] at h4
  exact h4.unique h

/-- The derivative of the exponent along a unit axis. -/
theorem hasDerivAt_action (hJ : ∀ x y, J x y = J y x) (hy : ‖y‖ = 1) (x : V → SpinSpace N) (i : V) :
    HasDerivAt (fun s => action J H (shift x i y s))
      (∑ k, J i k * along y x k + along y H i) 0 := by
  let a := along y x
  have h1 : HasDerivAt (fun s : ℝ => a i + s) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add (a i)
  have h2 := (hasDerivAt_energy hJ a i (a i + 0)).comp (0:ℝ) h1
  have h3 : HasDerivAt (fun s => ∑ k, along y H k * update a i s k) (along y H i) (a i + 0) := by
    have h : HasDerivAt (fun s => ∑ k, along y H k * update a i s k)
        (∑ k, along y H k * (if k = i then 1 else 0)) (a i + 0) :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_update_apply a i k _).const_mul _
    simpa using h
  have h4 := (h2.add (h3.comp (0:ℝ) h1)).add_const (action J H (drop y x))
  have h5 : update a i (a i + 0) = a := by rw [add_zero, update_eq_self]
  rw [h5, mul_one, mul_one] at h4
  refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [action_split hy, along_shift hy, drop_shift hy]
  rfl

/-- The weight of the components which are orthogonal to the first axis. -/
def rest (J : V → V → ℝ) (H : V → SpinSpace N) (p : SpinSpace N) (x : V → SpinSpace N) : ℝ :=
  Real.exp (action J H (drop p x))

omit [DecidableEq V] in
theorem contDiff_rest {n : ℕ∞ω} : ContDiff ℝ n (rest J H p) := by
  have h : ContDiff ℝ n (drop (V := V) p) := contDiff_pi.mpr fun i => by
    have h1 : ContDiff ℝ n fun x : V → SpinSpace N => x i :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => SpinSpace N) i).contDiff
    exact h1.sub ((contDiff_const.inner ℝ h1).smul contDiff_const)
  exact ((contDiff_action J H).comp h).exp

/-- The weight averaged over the signs on the first axis. -/
def folded (J : V → V → ℝ) (H : V → SpinSpace N) (p : SpinSpace N) (x : V → SpinSpace N) : ℝ :=
  mass J (along p H) (along p x) * rest J H p x

theorem contDiff_folded {n : ℕ∞ω} : ContDiff ℝ n (folded J H p) :=
  (contDiff_mass.comp (contDiff_along p)).mul contDiff_rest

theorem continuous_folded : Continuous (folded J H p) := (contDiff_folded (n := 0)).continuous

/-- Average over the signs on the first axis at fixed absolute coordinates. -/
theorem integral_folded (hp : ‖p‖ = 1) {G : (V → SpinSpace N) → ℝ} (hG : Continuous G) (r : V → ℝ)
    (h : ∀ s σ, G (scale r (mirror p s σ)) = G (scale r σ)) :
    ∫ σ, G (scale r σ) * Real.exp (action J H (scale r σ)) ∂prior V N =
      ∫ σ, G (scale r σ) * folded J H p (scale r σ) ∂prior V N := by
  have hs : Continuous fun σ : V → Spin N => scale r σ :=
    continuous_scale.comp (continuous_const.prodMk continuous_id)
  have ha (s : V → ℤˣ) (σ : V → Spin N) :
      along p (scale r (mirror p s σ)) = signed s (along p (scale r σ)) := by
    funext i
    have := congrFun (along_mirror hp s σ) i
    simp only [along, vectors, signed] at this
    simp only [along, scale, real_inner_smul_right, signed, this]
    ring
  have hd (s : V → ℤˣ) (σ : V → Spin N) :
      drop p (scale r (mirror p s σ)) = drop p (scale r σ) := by
    funext i
    have := congrFun (drop_mirror hp s σ) i
    simp only [drop, vectors] at this
    simp only [drop, scale, real_inner_smul_right, mul_smul, ← smul_sub, this]
  let F (s : V → ℤˣ) (σ : V → Spin N) : ℝ :=
    Real.exp (energy J (signed s (along p (scale r σ))) +
      ∑ i, along p H i * signed s (along p (scale r σ)) i) * (G (scale r σ) * rest J H p (scale r σ))
  have h1 (s : V → ℤˣ) : ∫ σ, G (scale r σ) * Real.exp (action J H (scale r σ)) ∂prior V N =
      ∫ σ, F s σ ∂prior V N := by
    rw [← integral_mirror p s fun σ => G (scale r σ) * Real.exp (action J H (scale r σ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [F, h, rest]
    rw [action_split hp, ha, hd, Real.exp_add]
    ring
  have hF (s : V → ℤˣ) : Integrable (F s) (prior V N) := by
    refine integrable_prior ?_
    have c1 : Continuous fun σ : V → Spin N => signed s (along p (scale r σ)) :=
      (FixedCenter.Large.Wick.continuous_signed s).comp ((continuous_along p).comp hs)
    have c2 := FixedCenter.Large.Wick.continuous_energy J
    exact (((c2.comp c1).add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp c1))).rexp).mul
        ((hG.comp hs).mul ((contDiff_rest (n := 0)).continuous.comp hs))
  have hc : (Fintype.card (V → ℤˣ) : ℝ) = 2 ^ Fintype.card V := by
    have hu : Fintype.card ℤˣ = 2 := by decide
    rw [Fintype.card_fun, hu]
    push_cast
    rfl
  have h2 : ∑ s : V → ℤˣ, ∫ σ, F s σ ∂prior V N =
      2 ^ Fintype.card V * ∫ σ, G (scale r σ) * Real.exp (action J H (scale r σ)) ∂prior V N := by
    rw [← hc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun s _ => (h1 s).symm
  have h3 : ∑ s : V → ℤˣ, ∫ σ, F s σ ∂prior V N =
      2 ^ Fintype.card V * ∫ σ, G (scale r σ) * folded J H p (scale r σ) ∂prior V N := by
    rw [← integral_finsetSum _ fun s _ => hF s, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [F, folded, mass, signSum, one_mul]
    rw [← Finset.sum_mul]
    field_simp
  exact mul_left_cancel₀ (by positivity : (2:ℝ) ^ Fintype.card V ≠ 0) (h2.symm.trans h3)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
