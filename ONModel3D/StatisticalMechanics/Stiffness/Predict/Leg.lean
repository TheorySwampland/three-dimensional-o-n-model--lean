module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Flow
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Tactic

/-! Integration by parts in the vector at one site, continuity/real-wick.md, lines
78–87. The rotations of the sphere give its divergence theorem, and with the
radial density one factor of the vector becomes one visit of a path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function Set FixedCenter.Large.Wick
open PhaseDiagram (rotateSpin rotateSpin_measurePreserving)
open PhaseDiagram.Infrared (Generator hasDerivAt_integral_compact)
open LeeYang (prior)
open scoped InnerProductSpace

section Sphere

variable {N : ℕ+} {g : SpinSpace N → ℝ} {g' : SpinSpace N → SpinSpace N →L[ℝ] ℝ}

theorem integrable_sphere {f : SpinSpace N → ℝ} (hf : Continuous f) :
    Integrable (fun s : Spin N => f s.val) (sphereLaw N) :=
  (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (x y z : ℝ) :
    ∫ ω, (x * a ω + y * b ω - z * c ω) ∂μ = x * ∫ ω, a ω ∂μ + y * ∫ ω, b ω ∂μ - z * ∫ ω, c ω ∂μ := by
  have h : Integrable (fun ω => x * a ω + y * b ω) μ := (ha.const_mul x).add (hb.const_mul y)
  rw [integral_sub h (hc.const_mul z), integral_add (ha.const_mul x) (hb.const_mul y),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- The derivative along a rotation has zero mean. -/
theorem integral_generator (B : Generator N) (hg : ∀ y, HasFDerivAt g (g' y) y)
    (hc : Continuous g') : ∫ s : Spin N, g' s.val (B.op s.val) ∂sphereLaw N = 0 := by
  have h0 : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have hr : Continuous fun p : ℝ × Spin N => B.rotation p.1 p.2.val :=
    B.continuous_rotation.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hd := hasDerivAt_integral_compact (μ := sphereLaw N)
    (fun t (s : Spin N) => g (B.rotation t s.val))
    (fun t (s : Spin N) => g' (B.rotation t s.val) (B.op (B.rotation t s.val)))
    (fun t => h0.comp (hr.comp (continuous_const.prodMk continuous_id)))
    ((hc.comp hr).clm_apply (B.op.continuous.comp hr))
    (fun t s => (hg _).comp_hasDerivAt t (B.hasDerivAt_rotation t s.val)) 0
  have hi (t : ℝ) : ∫ s : Spin N, g (B.rotation t s.val) ∂sphereLaw N =
      ∫ s : Spin N, g s.val ∂sphereLaw N :=
    (rotateSpin_measurePreserving (B.rotation t)).integral_comp
      (rotateSpin (B.rotation t)).measurableEmbedding fun s : Spin N => g s.val
  have hz := hd.unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hi))
  simpa only [B.rotation_zero_apply] using hz

/-- The rotation from `v` to `e`. -/
def turnOf (e v : SpinSpace N) : Generator N where
  op := (innerSL ℝ v).smulRight e - (innerSL ℝ e).smulRight v
  skew x y := by
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x]
    ring

theorem turnOf_apply (e v x : SpinSpace N) : (turnOf e v).op x = ⟪v, x⟫_ℝ • e - ⟪e, x⟫_ℝ • v := rfl

/-- The divergence theorem on the sphere for the tangential part of `e`. -/
theorem integral_tangent (e : SpinSpace N) (hg : ∀ y, HasFDerivAt g (g' y) y) (hc : Continuous g') :
    ((N : ℕ) - 1 : ℝ) * ∫ s : Spin N, ⟪e, s.val⟫_ℝ * g s.val ∂sphereLaw N +
      ∫ s : Spin N, ⟪e, s.val⟫_ℝ * g' s.val s.val ∂sphereLaw N =
        ∫ s : Spin N, g' s.val e ∂sphereLaw N := by
  have h0 : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let G (k : Fin N) (y : SpinSpace N) : SpinSpace N →L[ℝ] ℝ :=
    ⟪b k, y⟫_ℝ • g' y + g y • innerSL ℝ (b k)
  have hG (k : Fin N) (y : SpinSpace N) : HasFDerivAt (fun y => ⟪b k, y⟫_ℝ * g y) (G k y) y :=
    ((innerSL ℝ (b k)).hasFDerivAt (x := y)).mul (hg y)
  have cG (k : Fin N) : Continuous (G k) := by
    simp only [G]
    fun_prop
  have h1 (k : Fin N) := integral_generator (turnOf e (b k)) (hG k) (cG k)
  have h2 : ∑ k, ∫ s : Spin N, G k s.val ((turnOf e (b k)).op s.val) ∂sphereLaw N = 0 :=
    Finset.sum_eq_zero fun k _ => h1 k
  rw [← integral_finsetSum _ fun k _ =>
    integrable_sphere ((cG k).clm_apply (turnOf e (b k)).op.continuous)] at h2
  have e1 (s : Spin N) : ∑ k, G k s.val ((turnOf e (b k)).op s.val) =
      (1 - (N : ℕ) : ℝ) * (⟪e, s.val⟫_ℝ * g s.val) + (-1) * (⟪e, s.val⟫_ℝ * g' s.val s.val) -
        (-1) * g' s.val e := by
    have hs : ⟪s.val, s.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    have a1 : ∑ k, ⟪b k, s.val⟫_ℝ * ⟪b k, s.val⟫_ℝ = 1 := by
      refine Eq.trans ?_ ((b.sum_inner_mul_inner s.val s.val).trans hs)
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm s.val]
    have a2 : ∑ k, ⟪b k, s.val⟫_ℝ * ⟪b k, e⟫_ℝ = ⟪e, s.val⟫_ℝ := by
      rw [real_inner_comm, ← b.sum_inner_mul_inner s.val e]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm s.val]
    have a3 : ∑ k, ⟪b k, s.val⟫_ℝ * g' s.val (b k) = g' s.val s.val := by
      have h3 := congrArg (g' s.val) (b.sum_repr' s.val)
      rw [map_sum] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    have a4 (k : Fin N) : ⟪b k, b k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one]
      norm_num
    have e2 (k : Fin N) : G k s.val ((turnOf e (b k)).op s.val) =
        (⟪b k, s.val⟫_ℝ * ⟪b k, s.val⟫_ℝ) * g' s.val e -
          ⟪e, s.val⟫_ℝ * (⟪b k, s.val⟫_ℝ * g' s.val (b k)) +
            g s.val * (⟪b k, s.val⟫_ℝ * ⟪b k, e⟫_ℝ) - g s.val * ⟪e, s.val⟫_ℝ := by
      simp only [G, turnOf_apply, add_apply, smul_apply, map_sub, map_smul, smul_eq_mul,
        innerSL_apply_apply, a4]
      ring
    simp only [e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      a1, a2, a3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [e1] at h2
  have i1 := integrable_sphere (f := fun y => g' y e) (by fun_prop)
  have i2 := integrable_sphere (f := fun y => ⟪e, y⟫_ℝ * g y) (by fun_prop)
  have i3 := integrable_sphere (f := fun y => ⟪e, y⟫_ℝ * g' y y) (by fun_prop)
  rw [integral_three i2 i3 i1] at h2
  linarith

/-- The mean direction vanishes. -/
theorem integral_direction (e : SpinSpace N) : ∫ s : Spin N, ⟪e, s.val⟫_ℝ ∂sphereLaw N = 0 := by
  let U := LinearIsometryEquiv.neg ℝ (E := SpinSpace N)
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    fun s : Spin N => ⟪e, s.val⟫_ℝ
  have e1 (s : Spin N) : ⟪e, (rotateSpin U s).val⟫_ℝ = -⟪e, s.val⟫_ℝ := inner_neg_right _ _
  simp only [e1, integral_neg] at h
  linarith

/-- The radial equation solved from the origin, for amplitudes of either sign. -/
theorem radial_primitive (N : ℕ+) {A A' B : ℝ → ℝ} (hA : ∀ t, HasDerivAt A (A' t) t)
    (hB : Continuous B) (h : ∀ t, ((N : ℕ) - 1 : ℝ) * A t + t * A' t = t * B t) (h0 : A 0 = 0)
    (r : ℝ) : radial N r * (|r| * A |r|) = r * ∫ t in (0:ℝ)..r, radial N t * B |t| := by
  have key {r : ℝ} (hr : 0 ≤ r) : r ^ ((N : ℕ) - 1) * A r = ∫ t in (0:ℝ)..r, radial N t * B |t| := by
    have hc : Continuous fun t => t ^ ((N : ℕ) - 1) * A t := (continuous_pow _).mul
      (continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt)
    have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt (fun t => t ^ ((N : ℕ) - 1) * A t)
        (radial N t * B |t|) t := by
      refine ((hasDerivAt_pow ((N : ℕ) - 1) t).fun_mul (hA t)).congr_deriv ?_
      rw [radial, abs_of_pos ht.1]
      have hN : (((N : ℕ) - 1 : ℕ) : ℝ) = (N : ℕ) - 1 := by
        rw [Nat.cast_sub N.pos, Nat.cast_one]
      rcases Nat.eq_zero_or_pos ((N : ℕ) - 1) with hn | hn
      · have h1 := h t
        rw [← hN, hn, Nat.cast_zero, zero_mul, zero_add] at h1
        rw [hn]
        simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
        exact mul_left_cancel₀ ht.1.ne' h1
      · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hn
        have h1 := h t
        rw [← hN] at h1
        rw [hn] at h1 ⊢
        rw [Nat.add_sub_cancel, pow_succ]
        linear_combination t ^ n * h1
    have hi : IntervalIntegrable (fun t => radial N t * B |t|) volume 0 r :=
      (continuous_radial.mul (hB.comp continuous_abs)).intervalIntegrable _ _
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc.continuousOn hd hi
    rw [h1, h0, mul_zero, sub_zero]
  rcases le_total 0 r with hr | hr
  · rw [← key hr, radial, abs_of_nonneg hr]
    ring
  · have h1 := key (neg_nonneg.mpr hr)
    have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := r) fun t => radial N t * B |t|
    simp only [radial, abs_neg, neg_zero] at h1 h2
    rw [radial, abs_of_nonpos hr]
    simp only [radial]
    rw [h2, intervalIntegral.integral_symm, ← h1]
    ring

end Sphere

section Leg

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {f : (V → SpinSpace N) → ℝ} {f' : (V → SpinSpace N) → SpinSpace N →L[ℝ] ℝ}

omit [Fintype V] in
theorem hasFDerivAt_update_apply (y : V → SpinSpace N) (i x : V) (z : SpinSpace N) :
    HasFDerivAt (fun z => update y i z x)
      (if x = i then ContinuousLinearMap.id ℝ (SpinSpace N) else 0) z := by
  by_cases hx : x = i
  · subst hx
    simp only [update_self, ite_true]
    exact hasFDerivAt_id z
  · simpa [hx] using hasFDerivAt_const (y x) z

/-- The local field at one site. -/
def force (J : V → V → ℝ) (h y : V → SpinSpace N) (i : V) : SpinSpace N := h i + ∑ x, J i x • y x

omit [DecidableEq V] in
theorem continuous_force (i : V) : Continuous fun y => force J h y i := by
  unfold force
  fun_prop

theorem hasFDerivAt_action (hJ : ∀ x y, J x y = J y x) (y : V → SpinSpace N) (i : V) :
    HasFDerivAt (fun z => action J h (update y i z)) (innerSL ℝ (force J h y i)) (y i) := by
  have hu := hasFDerivAt_update_apply y i
  have h1 (x z : V) := ((hu x (y i)).inner ℝ (hu z (y i))).const_mul (J x z)
  have h2 (x : V) := (hasFDerivAt_const (h x) (y i)).inner ℝ (hu x (y i))
  have h3 := ((HasFDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) =>
    HasFDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) => h1 x z).mul_const (2:ℝ)⁻¹).add
      (HasFDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) => h2 x)
  have e (z : SpinSpace N) : action J h (update y i z) =
      (∑ x, ∑ z', J x z' * ⟪update y i z x, update y i z z'⟫_ℝ) * 2⁻¹ +
        ∑ x, ⟪h x, update y i z x⟫_ℝ := by rw [action, div_eq_mul_inv]
  simp only [e]
  refine h3.congr_fderiv ?_
  ext v
  have a1 (x : V) : (if x = i then ContinuousLinearMap.id ℝ (SpinSpace N) else 0) v =
      if x = i then v else 0 := by split_ifs <;> rfl
  simp only [update_eq_self, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, zero_apply, a1, smul_eq_mul,
    inner_zero_left, innerSL_apply_apply, force, inner_add_left, sum_inner,
    real_inner_smul_left, add_zero]
  have a2 (x z : V) : J x z * (⟪y x, if z = i then v else 0⟫_ℝ + ⟪if x = i then v else 0, y z⟫_ℝ) =
      (if z = i then J x z * ⟪y x, v⟫_ℝ else 0) + if x = i then J x z * ⟪y z, v⟫_ℝ else 0 := by
    split_ifs <;> simp [real_inner_comm, mul_add]
  have a3 (x : V) : ⟪h x, if x = i then v else 0⟫_ℝ = if x = i then ⟪h x, v⟫_ℝ else 0 := by
    split_ifs <;> simp
  simp only [a2, a3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have a4 : ∑ x, ∑ z, (if x = i then J x z * ⟪y z, v⟫_ℝ else 0) = ∑ z, J i z * ⟪y z, v⟫_ℝ := by
    rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have a5 : ∑ x, J x i * ⟪y x, v⟫_ℝ = ∑ x, J i x * ⟪y x, v⟫_ℝ :=
    Finset.sum_congr rfl fun x _ => by rw [hJ]
  rw [a4, a5]
  ring

/-- One factor of the vector at the site `i` is one visit of a path to this site. -/
theorem shell_leg (hJ : ∀ x y, J x y = J y x) (hf' : Continuous f') (i : V)
    (hc : Continuous f) (hd : ∀ y, HasFDerivAt (fun z => f (update y i z)) (f' y) (y i))
    (e : SpinSpace N) : shell J h (fun y => ⟪e, y i⟫_ℝ * f y) =
      sweep i (shell J h fun y => f' y e + f y * ⟪e, force J h y i⟫_ℝ) := by
  funext r
  let K (y : V → SpinSpace N) : ℝ := f y * Real.exp (action J h y)
  let K' (y : V → SpinSpace N) : SpinSpace N →L[ℝ] ℝ :=
    Real.exp (action J h y) • (f' y + f y • innerSL ℝ (force J h y i))
  have cK : Continuous K := hc.mul continuous_action.rexp
  have cK' : Continuous K' := continuous_action.rexp.smul (hf'.add
    (hc.smul ((innerSL ℝ).continuous.comp (continuous_force i))))
  have hK (y : V → SpinSpace N) (z : SpinSpace N) :
      HasFDerivAt (fun z => K (update y i z)) (K' (update y i z)) z := by
    have h1 := hd (update y i z)
    have h2 := (hasFDerivAt_action (h := h) hJ (update y i z) i).exp
    simp only [update_idem, update_self] at h1 h2
    refine (h1.fun_mul h2).congr_fderiv ?_
    ext v
    simp only [K', add_apply, smul_apply, smul_eq_mul]
    ring
  let Y (t : ℝ) (σ : V → Spin N) : V → SpinSpace N := update (joined (r, σ)) i (t • (σ i).val)
  have cσ (x : V) : Continuous fun σ : V → Spin N => (σ x).val :=
    continuous_subtypeVal.comp (continuous_apply x)
  have cj : Continuous fun σ : V → Spin N => joined (r, σ) :=
    continuous_joined.comp (continuous_const.prodMk continuous_id)
  have cY : Continuous (uncurry Y) :=
    (cj.comp continuous_snd).update i (continuous_fst.smul ((cσ i).comp continuous_snd))
  have cYt (t : ℝ) : Continuous (Y t) := cY.comp (continuous_const.prodMk continuous_id)
  have ce : Continuous fun σ : V → Spin N => ⟪e, (σ i).val⟫_ℝ := continuous_const.inner (cσ i)
  let A (t : ℝ) : ℝ := ∫ σ, ⟪e, (σ i).val⟫_ℝ * K (Y t σ) ∂prior V N
  let A' (t : ℝ) : ℝ := ∫ σ, ⟪e, (σ i).val⟫_ℝ * K' (Y t σ) (σ i).val ∂prior V N
  let B (t : ℝ) : ℝ := ∫ σ, K' (Y t σ) e ∂prior V N
  have hi {g : (V → Spin N) → ℝ} (hg : Continuous g) : Integrable g (prior V N) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have c1 (t : ℝ) : Continuous fun σ : V → Spin N => ⟪e, (σ i).val⟫_ℝ * K (Y t σ) :=
    ce.mul (cK.comp (cYt t))
  have c2 (t : ℝ) : Continuous fun σ : V → Spin N => ⟪e, (σ i).val⟫_ℝ * K' (Y t σ) (σ i).val :=
    ce.mul ((cK'.comp (cYt t)).clm_apply (cσ i))
  have c3 (t : ℝ) : Continuous fun σ : V → Spin N => K' (Y t σ) e :=
    (cK'.comp (cYt t)).clm_apply continuous_const
  have hAd (t : ℝ) : HasDerivAt A (A' t) t := by
    refine hasDerivAt_integral_compact (μ := prior V N)
      (fun t σ => ⟪e, (σ i).val⟫_ℝ * K (Y t σ))
      (fun t σ => ⟪e, (σ i).val⟫_ℝ * K' (Y t σ) (σ i).val)
      c1
      ((ce.comp continuous_snd).mul ((cK'.comp cY).clm_apply ((cσ i).comp continuous_snd)))
      (fun t σ => ?_) t
    have h1 := (hK (joined (r, σ)) (t • (σ i).val)).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (σ i).val)
    simpa using h1.const_mul ⟪e, (σ i).val⟫_ℝ
  have hBc : Continuous B := by
    have := continuous_parametric_integral_of_continuous (μ := prior V N) (s := univ)
      (f := fun t σ => K' (Y t σ) e) ((cK'.comp cY).clm_apply continuous_const) isCompact_univ
    simp only [Measure.restrict_univ] at this
    exact this
  have hres {g : (V → Spin N) → ℝ} (hg : Continuous g) : ∫ σ, g σ ∂prior V N =
      ∫ σ, ∫ s, g (update σ i s) ∂sphereLaw N ∂prior V N := Mark.integral_resample (sphereLaw N) i (hi hg)
  have hYu (t : ℝ) (σ : V → Spin N) (s : Spin N) :
      Y t (update σ i s) = update (joined (r, σ)) i (t • s.val) := by
    funext x
    by_cases hx : x = i
    · subst hx
      simp [Y]
    · simp [Y, joined, hx]
  have hode (t : ℝ) : ((N : ℕ) - 1 : ℝ) * A t + t * A' t = t * B t := by
    have i1 := hi (c1 t)
    have i2 := hi (c2 t)
    have i3 := hi (c3 t)
    have c4 : Continuous fun σ : V → Spin N => ((N : ℕ) - 1 : ℝ) * (⟪e, (σ i).val⟫_ℝ * K (Y t σ)) +
        t * (⟪e, (σ i).val⟫_ℝ * K' (Y t σ) (σ i).val) - t * K' (Y t σ) e :=
      ((continuous_const.mul (c1 t)).add (continuous_const.mul (c2 t))).sub
        (continuous_const.mul (c3 t))
    have h1 : ∫ σ, (((N : ℕ) - 1 : ℝ) * (⟪e, (σ i).val⟫_ℝ * K (Y t σ)) +
        t * (⟪e, (σ i).val⟫_ℝ * K' (Y t σ) (σ i).val) - t * K' (Y t σ) e) ∂prior V N = 0 := by
      rw [hres c4]
      refine integral_eq_zero_of_ae (ae_of_all _ fun σ => ?_)
      simp only [hYu, update_self, Pi.zero_apply]
      let g (z : SpinSpace N) : ℝ := K (update (joined (r, σ)) i (t • z))
      let g' (z : SpinSpace N) : SpinSpace N →L[ℝ] ℝ := t • K' (update (joined (r, σ)) i (t • z))
      have cu : Continuous fun z : SpinSpace N => update (joined (r, σ)) i (t • z) :=
        continuous_const.update i (continuous_id.const_smul t)
      have hg (z) : HasFDerivAt g (g' z) z := by
        have h2 := (hK (joined (r, σ)) (t • z)).comp z ((hasFDerivAt_id z).const_smul t)
        refine h2.congr_fderiv ?_
        ext v
        simp [g']
      have cg' : Continuous g' := (cK'.comp cu).const_smul t
      have h3 := integral_tangent e hg cg'
      have cg : Continuous g := cK.comp cu
      have cq : Continuous fun z : SpinSpace N => K' (update (joined (r, σ)) i (t • z)) := cK'.comp cu
      have j1 := integrable_sphere (f := fun z => ⟪e, z⟫_ℝ * g z) (by fun_prop)
      have j2 := integrable_sphere (f := fun z => ⟪e, z⟫_ℝ *
        K' (update (joined (r, σ)) i (t • z)) z) (by fun_prop)
      have j3 := integrable_sphere (f := fun z => K' (update (joined (r, σ)) i (t • z)) e)
        (by fun_prop)
      refine (integral_three j1 j2 j3 _ _ _).trans ?_
      simp only [g', smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm _ t] at h3
      linarith
    rw [integral_three i1 i2 i3] at h1
    exact sub_eq_zero.mp h1
  have hA0 : A 0 = 0 := by
    change ∫ σ, ⟪e, (σ i).val⟫_ℝ * K (Y 0 σ) ∂prior V N = 0
    rw [hres (c1 0)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun σ => ?_)
    simp only [hYu, update_self, zero_smul, Pi.zero_apply]
    rw [integral_mul_const, integral_direction, zero_mul]
  have key := radial_primitive N hAd hBc hode hA0 (r i)
  let C : ℝ := ∏ x ∈ Finset.univ.erase i, radial N (r x)
  have hrad (t : ℝ) : radius N (update r i t) = radial N t * C := by
    rw [radius, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    exact congrArg _ (Finset.prod_congr rfl fun x hx => by
      rw [update_of_ne (Finset.ne_of_mem_erase hx)])
  have hj (t : ℝ) (σ : V → Spin N) : joined (update r i t, σ) = Y |t| σ := by
    funext x
    by_cases hx : x = i
    · subst hx
      simp [Y, joined]
    · simp [Y, joined, hx]
  have e1 : shell J h (fun y => ⟪e, y i⟫_ℝ * f y) r = C * (radial N (r i) * (|r i| * A |r i|)) := by
    have h1 := hrad (r i)
    have h2 := hj (r i)
    rw [update_eq_self] at h1 h2
    have h3 : total J h (fun y => ⟪e, y i⟫_ℝ * f y) r = |r i| * A |r i| := by
      rw [total, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [h2, K]
      have h4 : Y |r i| σ i = |r i| • (σ i).val := by simp [Y]
      rw [h4, real_inner_smul_right]
      ring
    rw [shell, h1, h3]
    ring
  have e2 (t : ℝ) : shell J h (fun y => f' y e + f y * ⟪e, force J h y i⟫_ℝ) (update r i t) =
      C * (radial N t * B |t|) := by
    have h3 : total J h (fun y => f' y e + f y * ⟪e, force J h y i⟫_ℝ) (update r i t) = B |t| := by
      rw [total]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [hj, K', smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_comm e]
      ring
    rw [shell, hrad, h3]
    ring
  rw [e1, key, sweep]
  simp only [e2]
  rw [intervalIntegral.integral_const_mul]
  ring

end Leg

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
