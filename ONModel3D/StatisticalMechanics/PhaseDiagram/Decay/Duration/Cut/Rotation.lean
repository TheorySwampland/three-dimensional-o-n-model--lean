module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! The second moment of one spin has equal parts in all colours, at arbitrary total
squared radii. General radii are absorbed in the couplings by a change of scale of the
transverse coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.Critical.Charge
open MvPolynomial (X)

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E) {N : ℕ+} {i j : Fin N}

theorem square_swap (a b : Fin N) (x : I) :
    ∫ σ, (σ x).val a ^ 2 * Real.exp (spinEnergy g σ) ∂spinProduct N I =
      ∫ σ, (σ x).val b ^ 2 * Real.exp (spinEnergy g σ) ∂spinProduct N I := by
  let U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)
  let S : (I → Spin N) ≃ₜ (I → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin U
  have hS : MeasurePreserving S (spinProduct N I) (spinProduct N I) :=
    measurePreserving_pi (fun _ : I => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun _ => rotateSpin U) fun _ => rotateSpin_measurePreserving U
  rw [← hS.integral_comp S.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  have hx : (S σ x).val a = (σ x).val b := by
    change U (σ x).val a = _
    simp [U]
  have he : spinEnergy g (S σ) = spinEnergy g σ :=
    Finset.sum_congr rfl fun e _ => congrArg (g.coupling e * ·)
      (U.inner_map_map (σ (g.left e)).val (σ (g.right e)).val)
  change (S σ x).val a ^ 2 * Real.exp (spinEnergy g (S σ)) = _
  rw [hx, he]

omit [Fintype I] in
theorem planar_square (w : I → ℂ) (x : I) :
    (planar w (X (Sum.inl x) * (X (Sum.inr x) * 1))).re = ‖w x‖ ^ 2 := by
  simp only [planar, map_mul, mul_one, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
    Sum.elim_inl, Sum.elim_inr, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Two planar colours carry twice the second moment of a transverse one. -/
theorem moment_square (h : i ≠ j) (m : Residual i j) (x : I) :
    moment g h (fun _ => 1) (X (Sum.inl x) * (X (Sum.inr x) * 1)) =
      2 * moment g h (fun τ => τ x m ^ 2) 1 := by
  have hc (a : Fin N) : Integrable (fun σ : I → Spin N => (σ x).val a ^ 2 *
      Real.exp (spinEnergy g σ)) (spinProduct N I) := by
    have hs : Continuous fun σ : I → Spin N => (σ x).val a :=
      (EuclideanSpace.proj a).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
    exact ((hs.pow 2).mul (Real.continuous_exp.comp (continuous_spinEnergy g)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hl : moment g h (fun _ => 1) (X (Sum.inl x) * (X (Sum.inr x) * 1)) =
      ∫ σ, (σ x).val i ^ 2 * Real.exp (spinEnergy g σ) +
        (σ x).val j ^ 2 * Real.exp (spinEnergy g σ) ∂spinProduct N I := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    have hn : ‖coord i j (σ x)‖ ^ 2 = (σ x).val i ^ 2 + (σ x).val j ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [coord, Complex.normSq_apply, sq]
    change (planar (fun x => coord i j (σ x)) _).re * 1 * _ = _
    rw [planar_square, hn]
    ring
  have hr : moment g h (fun τ => τ x m ^ 2) 1 =
      ∫ σ, (σ x).val m.val ^ 2 * Real.exp (spinEnergy g σ) ∂spinProduct N I := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    change (planar (fun x => coord i j (σ x)) 1).re * (spinProj i j (σ x)).val m ^ 2 * _ = _
    rw [map_one, Complex.one_re, one_mul, spinProj_apply]
  rw [hl, integral_add (hc i) (hc j), square_swap g i m.val x, square_swap g j m.val x, hr, two_mul]

/-- The graph with the radii `√ r` absorbed in its couplings. -/
def stretch (r : I → ℝ) : Bridge.Graph I E where
  left := g.left
  right := g.right
  coupling := g.weaken r
  nonneg := g.weaken_nonneg r

theorem vacuum_stretch {r s : I → ℝ} (hr : 0 ≤ r) : Z (stretch g r) s = Z g (r * s) := by
  have h : (stretch g r).weaken s = g.weaken (r * s) := by
    funext e
    change g.coupling e * √(r (g.left e)) * √(r (g.right e)) * √(s (g.left e)) * √(s (g.right e)) =
      g.coupling e * √(r (g.left e) * s (g.left e)) * √(r (g.right e) * s (g.right e))
    rw [Real.sqrt_mul (hr _), Real.sqrt_mul (hr _)]
    ring
  rw [Z, Z, vacuum, vacuum, h]
  rfl

/-- The change of scale of the transverse coordinates. -/
def dilate (i j : Fin N) (r : I → ℝ) : (I → Transverse i j) →ₗ[ℝ] (I → Transverse i j) :=
  LinearMap.pi fun x => √(r x) • LinearMap.proj x

omit [Fintype I] in
theorem dilate_det {r : I → ℝ} (hr : ∀ x, 0 < r x) : LinearMap.det (dilate i j r) ≠ 0 := by
  have h : dilate i j r ∘ₗ dilate i j (fun x => (r x)⁻¹) = LinearMap.id := by
    ext1 τ
    funext x
    change √(r x) • √((r x)⁻¹) • τ x = τ x
    rw [smul_smul, ← Real.sqrt_mul (hr x).le, mul_inv_cancel₀ (hr x).ne', Real.sqrt_one, one_smul]
  have hd := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  exact left_ne_zero_of_mul (hd.trans_ne one_ne_zero)

omit [Fintype I] in
theorem drift_dilate (r : I → ℝ) (τ : I → Transverse i j) :
    drift g (dilate i j r τ) = drift (stretch g r) τ := by
  refine Finset.sum_congr rfl fun e _ => ?_
  change g.coupling e * ⟪√(r (g.left e)) • τ (g.left e), √(r (g.right e)) • τ (g.right e)⟫_ℝ =
    g.coupling e * √(r (g.left e)) * √(r (g.right e)) * ⟪τ (g.left e), τ (g.right e)⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Mixtures at the squared radii `r` are mixtures at radius one after a change of scale. -/
theorem blend_dilate {r : I → ℝ} (hr : ∀ x, 0 < r x) {φ : (I → Transverse i j) → ℝ≥0∞}
    (hφ : Measurable φ) {F : Reading I} (hF : Measurable F) :
    ENNReal.ofReal |(LinearMap.det (dilate i j r))⁻¹| * blend volume φ F r =
      blend volume (fun τ => φ (dilate i j r τ)) (fun s => F (r * s)) 1 := by
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (I → Transverse i j))
    (dilate_det (i := i) (j := j) hr)
  have hc : Continuous (dilate i j r) := LinearMap.continuous_of_finiteDimensional _
  rw [blend, ← smul_eq_mul, ← lintegral_smul_measure, ← hm, lintegral_map
    (measurable_slice hφ hF r) hc.measurable]
  refine lintegral_congr fun τ => ?_
  have hn (x : I) : ‖dilate i j r τ x‖ ^ 2 = r x * ‖τ x‖ ^ 2 := by
    change ‖√(r x) • τ x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hr x).le]
  have hi : dilate i j r τ ∈ inside r ↔ τ ∈ inside 1 := by
    simp only [inside, mem_ofPred_eq, hn, Pi.one_apply]
    exact forall_congr' fun x => mul_lt_iff_lt_one_right (hr x)
  have hs : rest r (dilate i j r τ) = r * rest 1 τ := by
    funext x
    simp only [rest, hn, Pi.mul_apply, Pi.one_apply]
    ring
  by_cases h : τ ∈ inside 1
  · rw [indicator_of_mem h, indicator_of_mem (hi.mpr h), hs]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hi.mp h)]

variable [DecidableEq I]

theorem isotropic_one (h : i ≠ j) (m : Residual i j) (x : I) :
    2 * blend volume (tilt g fun τ : I → Transverse i j => τ x m ^ 2) (Z g) 1 =
      blend volume (tilt g fun _ : I → Transverse i j => 1) (fun s => ENNReal.ofReal (s x) * Z g s) 1 := by
  have hH : Continuous fun τ : I → Transverse i j => τ x m ^ 2 :=
    ((EuclideanSpace.proj m).continuous.comp (continuous_apply x)).pow 2
  have h₁ := moment_blend g h hH (fun _ => sq_nonneg _) 1
  have h₂ := moment_blend g h (H := fun _ => 1) continuous_const (fun _ => zero_le_one)
    (X (Sum.inl x) * (X (Sum.inr x) * 1))
  rw [moment_square g h m x, ENNReal.ofReal_mul zero_le_two, h₁, ENNReal.ofReal_ofNat,
    mul_left_comm] at h₂
  have hc := (ENNReal.mul_right_inj (pow_ne_zero _ (scale_ne_zero i j))
    (ENNReal.pow_ne_top (scale_ne_top i j))).mp h₂
  rw [show value g 1 = Z g from funext (value_one g)] at hc
  rw [hc]
  apply blend_congr
  intro s hs _
  rw [value_square g hs, value_one]

/-- The equal parts of the second moment at arbitrary squared radii. -/
theorem isotropic (h : i ≠ j) (m : Residual i j) (x : I) (r : I → ℝ) :
    2 * blend volume (tilt g fun τ : I → Transverse i j => τ x m ^ 2) (Z g) r =
      blend volume (tilt g fun _ : I → Transverse i j => 1) (fun s => ENNReal.ofReal (s x) * Z g s) r := by
  have hH : Continuous fun τ : I → Transverse i j => τ x m ^ 2 :=
    ((EuclideanSpace.proj m).continuous.comp (continuous_apply x)).pow 2
  have hx : Measurable fun s : I → ℝ => ENNReal.ofReal (s x) :=
    (measurable_pi_apply x).ennreal_ofReal
  by_cases hr : ∀ y, 0 < r y
  · have hd := dilate_det (i := i) (j := j) hr
    have hc : ENNReal.ofReal |(LinearMap.det (dilate i j r))⁻¹| ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hd))).ne'
    refine (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).mp ?_
    have hr₀ : 0 ≤ r := fun y => (hr y).le
    have h₁ : (fun τ : I → Transverse i j => tilt g (fun τ => τ x m ^ 2) (dilate i j r τ)) =
        fun τ => ENNReal.ofReal (r x) * tilt (stretch g r) (fun τ => τ x m ^ 2) τ := by
      funext τ
      rw [tilt, tilt, drift_dilate, ← ENNReal.ofReal_mul (hr₀ x)]
      change ENNReal.ofReal ((√(r x) * τ x m) ^ 2 * _) = _
      rw [mul_pow, Real.sq_sqrt (hr₀ x), mul_assoc]
    have h₂ : (fun τ : I → Transverse i j => tilt g (fun _ => 1) (dilate i j r τ)) =
        tilt (stretch g r) fun _ => 1 := by
      funext τ
      rw [tilt, tilt, drift_dilate]
    have hz : (fun s => Z g (r * s)) = Z (stretch g r) := by
      funext s
      exact (vacuum_stretch g hr₀).symm
    have hw : (fun s => ENNReal.ofReal ((r * s) x) * Z g (r * s)) =
        fun s => ENNReal.ofReal (r x) * (ENNReal.ofReal (s x) * Z (stretch g r) s) := by
      funext s
      rw [Pi.mul_apply, ENNReal.ofReal_mul (hr₀ x), mul_assoc, vacuum_stretch g hr₀]
    have hs : blend volume (fun τ : I → Transverse i j => ENNReal.ofReal (r x) *
        tilt (stretch g r) (fun τ => τ x m ^ 2) τ) (Z (stretch g r)) 1 = ENNReal.ofReal (r x) *
          blend volume (tilt (stretch g r) fun τ : I → Transverse i j => τ x m ^ 2)
            (Z (stretch g r)) 1 := by
      rw [← blend_scale volume (measurable_tilt _ hH) (measurable_Z _)]
      refine lintegral_congr fun τ => congrFun (congrArg _ (funext fun τ => ?_)) τ
      ring
    rw [mul_left_comm, blend_dilate hr (measurable_tilt g hH) (measurable_Z g),
      blend_dilate (F := fun s => ENNReal.ofReal (s x) * Z g s) hr
        (measurable_tilt g continuous_const) (hx.mul (measurable_Z g)),
      h₁, h₂, hz, hw, hs, blend_scale (F := fun s => ENNReal.ofReal (s x) * Z (stretch g r) s) volume
        (measurable_tilt _ continuous_const) (hx.mul (measurable_Z _)), mul_left_comm, isotropic_one (stretch g r) h m x]
  · have he (φ : (I → Transverse i j) → ℝ≥0∞) (F : Reading I) : blend volume φ F r = 0 := by
      obtain ⟨y, hy⟩ := not_forall.mp hr
      refine (lintegral_congr fun τ => indicator_of_notMem (fun hτ => hy ?_) _).trans lintegral_zero
      exact (sq_nonneg _).trans_lt (hτ y)
    rw [he, he, mul_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
