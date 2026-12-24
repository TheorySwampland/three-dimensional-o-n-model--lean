module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Kernel
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Slice

/-! The boundary functional of the limiting slope, continuity/orbit-score.md, (1).
For a vector test `u` on the left side it integrates the angle over the plane
against the normal derivative of the Newton potential of `div u`, made odd under
the reflection. It is the limit of the covariances with smooth cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact grad div dot)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair newtonPair_symm)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (axisDerivative)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped ContDiff Topology

/-- The divergence made odd under the reflection. -/
def oddPart (u : Fin 3 → RealTest) : RealTest := div u - mirrorTest (div u)

/-- The normal derivative of the potential of the odd divergence. -/
def normalSlope (u : Fin 3 → RealTest) : Point 2 → ℝ := potential (axisDerivative 0 (oddPart u))

/-- The integral of the angle over the plane against the normal slope. -/
def trace (u : Fin 3 → RealTest) (b : RealTest) : ℝ :=
  ∫ x : Fin 2 → ℝ, b (planePoint 0 x) * normalSlope u (planePoint 0 x)

variable {u : Fin 3 → RealTest} {b : RealTest}

theorem compact_oddPart (hu : Compact u) : HasCompactSupport (⇑(oddPart u)) :=
  (Joint.compact_div hu).sub (compact_mirrorTest (Joint.compact_div hu))

theorem contDiff_normalSlope (hu : Compact u) : ContDiff ℝ ∞ (normalSlope u) :=
  contDiff_potential (Joint.compact_axisDerivative 0 (compact_oddPart hu))

theorem div_single (h : RealTest) : div (Pi.single 0 h) = axisDerivative 0 h := by
  simp [div, Fin.sum_univ_three]

/-- The pairing with a cut gradient, integrated by parts in the normal direction. -/
theorem newtonPair_cut (F : RealTest) (hF : HasCompactSupport (⇑F)) (hb : HasCompactSupport (⇑b))
    (η : ℝ) : newtonPair F (div (cutField (below η) (grad b))) =
      -(∫ x, cut (below η) b x * F x) +
        ∫ x : Point 2, deriv (below η) (x 0) * (b x * potential (axisDerivative 0 F) x) := by
  let ζ := cut (below η) b
  let h := cut (deriv (below η)) b
  have hc := contDiff_below η
  have hc' := contDiff_deriv_below η
  have hh : HasCompactSupport (⇑h) := compact_cut _ hb
  have h1 : grad ζ = cutField (below η) (grad b) + Pi.single 0 h := by
    funext i
    ext x
    change axisDerivative i (cut (below η) b) x = cut (below η) (grad b i) x + (Pi.single 0 h : Fin 3 → RealTest) i x
    rw [axisDerivative_cut hc hb, cut_apply hc (Joint.compact_grad hb i)]
    refine congrArg _ ?_
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same, ite_eq_left rfl]
      exact (cut_apply hc' hb x).symm
    · rw [Pi.single_eq_of_ne hi, ite_eq_right hi]
      rfl
  have h2 : div (cutField (below η) (grad b)) = div (grad ζ) - axisDerivative 0 h := by
    rw [h1, div_add, div_single, add_sub_cancel_right]
  have hp := contDiff_potential hF
  have h3 : ∫ x, potential F x * axisDerivative 0 h x = -∫ x, potential (axisDerivative 0 F) x * h x := by
    have hq := (contDiff_potential (Joint.compact_axisDerivative 0 hF)).continuous
    have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Point 2)))
      (f := potential F) (g := h) (v := Pi.single 0 1) ?_ ?_ ?_
      (fun x _ => hp.differentiable (by simp) x) fun x _ => (h.smooth 1).differentiable one_ne_zero x
    · simp only [fderiv_potential hF] at h4
      exact h4
    · simp only [fderiv_potential hF]
      exact (hq.mul h.continuous).integrable_of_hasCompactSupport hh.mul_left
    · exact (hp.continuous.mul (axisDerivative 0 h).continuous).integrable_of_hasCompactSupport
        (Joint.compact_axisDerivative 0 hh).mul_left
    · exact (hp.continuous.mul h.continuous).integrable_of_hasCompactSupport hh.mul_left
  rw [h2, newtonPair_symm, newtonPair_sub_left, Joint.newtonPair_div_grad, newtonPair_symm,
    newtonPair_eq, h3, sub_neg_eq_add]
  refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
  change _ * cut (deriv (below η)) b x = _
  rw [cut_apply hc' hb]
  ring

/-- The boundary functional is the limit of the cut covariances. -/
theorem tendsto_trace (hu : Compact u) {d : ℝ} (hd : d < 0) (hl : ∀ i, IsBelow d (u i))
    (hb : HasCompactSupport (⇑b)) :
    Tendsto (fun η => dot u (grad b) - newtonPair (oddPart u) (div (cutField (below η) (grad b))))
      (𝓝[>] 0) (𝓝 (trace u b)) := by
  have hH : Continuous fun x => b x * normalSlope u x := b.continuous.mul (contDiff_normalSlope hu).continuous
  have h := tendsto_unit_mass hH hb.mul_right
  refine h.congr' ?_
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < -d / 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, h1] with η hη h2
  have hη : 0 < η := hη
  have h3 : ∫ x, cut (below η) b x * oddPart u x = ∫ x, b x * div u x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    change cut (below η) b x * (div u x - div u (back x)) = _
    rw [cut_apply (contDiff_below η) hb]
    change _ = b x * div u x
    have hdiv := IsBelow.div hl
    rcases le_or_gt (x 0) d with h4 | h4
    · rw [below_one hη (by linarith), hdiv (back x) (by rw [back_zero]; linarith)]
      ring
    · rw [hdiv x h4]
      rcases le_or_gt (-η) (x 0) with h5 | h5
      · rw [below_zero hη h5]
        ring
      · rw [hdiv (back x) (by rw [back_zero]; linarith)]
        ring
  rw [newtonPair_cut _ (compact_oddPart hu) hb, h3, Joint.dot_comm, Joint.dot_grad]
  simp only [neg_mul, integral_neg, normalSlope]
  ring

/-- The functional is bounded by the supremum of the angle on a cube. -/
theorem trace_le (hu : Compact u) (M : ℕ) : ∃ C : ℝ, ∀ (b : RealTest) (B : ℝ),
    (∀ x : Point 2, (∃ i, (M:ℝ) < |x i|) → b x = 0) → (∀ x, |b x| ≤ B) → |trace u b| ≤ C * B := by
  let K : Set (Fin 2 → ℝ) := Metric.closedBall 0 M
  let n (x : Fin 2 → ℝ) : ℝ := |normalSlope u (planePoint 0 x)|
  have hn : Continuous n := ((contDiff_normalSlope hu).continuous.comp
    (continuous_planePoint.comp (continuous_const.prodMk continuous_id))).abs
  have hi : IntegrableOn n K := hn.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨∫ x in K, n x, fun b B hb hB => ?_⟩
  have h0 (x : Fin 2 → ℝ) (hx : x ∉ K) : b (planePoint 0 x) = 0 := by
    refine hb _ ?_
    by_contra hn
    simp only [not_exists, not_lt] at hn
    refine hx (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr
      fun j => ?_))
    have := hn j.succ
    rwa [planePoint_succ] at this
  rw [trace, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => by
    rw [h0 x hx, zero_mul]), ← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.mul_const B) (.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- The compactly supported tests. -/
def compactTests : Submodule ℝ RealTest where
  carrier := {b | HasCompactSupport (⇑b)}
  add_mem' h h' := h.add h'
  zero_mem' := HasCompactSupport.zero
  smul_mem' c _ h := h.smul_left (f := fun _ => c)

theorem integrable_trace (hu : Compact u) (hb : HasCompactSupport (⇑b)) :
    Integrable fun x : Fin 2 → ℝ => b (planePoint 0 x) * normalSlope u (planePoint 0 x) := by
  have hH : Continuous fun x => b x * normalSlope u x := b.continuous.mul (contDiff_normalSlope hu).continuous
  exact (hH.comp (continuous_planePoint.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (compact_slice (H := fun x => b x * normalSlope u x) hb.mul_right 0)

/-- The boundary functional extends to a linear functional on all tests. -/
theorem exists_traceLinear (hu : Compact u) : ∃ ℓ : RealTest →ₗ[ℝ] ℝ,
    ∀ b : RealTest, HasCompactSupport (⇑b) → ℓ b = trace u b := by
  let f : compactTests →ₗ[ℝ] ℝ :=
    { toFun := fun b => trace u b.val
      map_add' := fun b g => by
        rw [trace, trace, trace, ← integral_add (integrable_trace hu b.property)
          (integrable_trace hu g.property)]
        exact integral_congr_ae (.of_forall fun x => add_mul _ _ _)
      map_smul' := fun c b => by
        rw [trace, trace, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => mul_assoc _ _ _) }
  obtain ⟨ℓ, hℓ⟩ := f.exists_extend
  exact ⟨ℓ, fun b hb => congrArg (fun g => g ⟨b, hb⟩) hℓ⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
