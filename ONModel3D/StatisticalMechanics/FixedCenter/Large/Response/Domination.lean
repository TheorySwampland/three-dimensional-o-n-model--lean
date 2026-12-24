module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.FieldBound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action

/-! Gaussian domination on a dyadic torus in a homogeneous field,
uniform-phase-diagram/ordered/torus.md (5) as used in ordering/bubble.md (3).
Only spatial differences are shifted, so a common continuous weight at every
site passes through each reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response

open MeasureTheory Filter PhaseDiagram PhaseDiagram.Periodic
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open StatMech.FrontierA

variable {N : ℕ+} {k : ℕ} {β : ℝ} (w : C(Spin N, ℝ))

def siteWeight {T : Type} [Fintype T] (η : T → Spin N) : ℝ := ∏ x, w (η x)

theorem continuous_siteWeight (T : Type) [Fintype T] : Continuous (siteWeight w (T := T)) :=
  continuous_finsetProd _ fun x _ => w.continuous.comp (continuous_apply x)

def weightedPartition (β : ℝ) (f : Fields N k) : ℝ :=
  ∫ η, shiftedWeight β f η * siteWeight w η ∂spinProduct N (DyadicTorus k)

def weightedHalf (β : ℝ) {i : Fin 3} (f : HalfField N k i) : C(HalfConfig N k i, ℝ) :=
  halfWeight β f * ⟨siteWeight w, continuous_siteWeight w _⟩

theorem siteWeight_join {i : Fin 3} (η ζ : HalfConfig N k i) :
    siteWeight w (joinSpins N (halfEquiv k i) (η, ζ)) = siteWeight w η * siteWeight w ζ := by
  rw [siteWeight, ← (halfEquiv k i).prod_comp, Fintype.prod_sum_type]
  simp only [joinSpins_left, joinSpins_right, siteWeight]

theorem weightedPartition_halves (β : ℝ) (i : Fin 3) (f : Fields N k) :
    weightedPartition w β f = ReflectionKernel.integral (spinProduct N (Half k i)) β
      (boundaryFeature (lower i f)) (boundaryFeature (upper i f))
      (weightedHalf w β (lower i f)) (weightedHalf w β (upper i f)) := by
  have hm := joinSpins_preserving N (halfEquiv k i)
  have hi := ((continuous_shiftedWeight β f).mul
    (continuous_siteWeight w (DyadicTorus k))).integrable_of_hasCompactSupport
      (μ := spinProduct N (DyadicTorus k)) (.of_compactSpace _)
  rw [weightedPartition, ← hm.integral_comp' (fun η => shiftedWeight β f η * siteWeight w η)]
  refine (integral_prod _ (hm.integrable_comp_of_integrable hi)).trans ?_
  rw [ReflectionKernel.integral]
  refine integral_congr_ae (.of_forall fun η => integral_congr_ae (.of_forall fun ζ => ?_))
  change shiftedWeight β f (joinSpins N (halfEquiv k i) (η, ζ)) *
    siteWeight w (joinSpins N (halfEquiv k i) (η, ζ)) =
      halfWeight β (lower i f) η * siteWeight w η *
        (halfWeight β (upper i f) ζ * siteWeight w ζ) * _
  rw [shiftedWeight_factor, siteWeight_join]
  ring

theorem weightedPartition_translate (β : ℝ) (f : Fields N k) (t : DyadicTorus k) :
    weightedPartition w β (fun j => isingTorusTranslateField t (f j)) =
      weightedPartition w β f := by
  unfold weightedPartition
  rw [← integral_spinProduct_reindex (Equiv.addLeft t)
    (fun η => shiftedWeight β (fun j => isingTorusTranslateField t (f j)) η * siteWeight w η)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  exact congrArg₂ (· * ·) (shiftedWeight_translate β f t η)
    (Fintype.prod_equiv (Equiv.addLeft t) _ _ fun x => rfl)

theorem weightedPartition_const (c : Fin N → ℝ) :
    weightedPartition w β (fun j _ => c j : Fields N k) =
      weightedPartition w β (0 : Fields N k) := by
  refine integral_congr_ae (.of_forall fun η => ?_)
  simp only [shiftedWeight, isingTorusDirichlet, isingTorusDirichletBilinear,
    Pi.add_apply, Pi.zero_apply, add_sub_add_right_eq_sub, add_zero]

theorem weightedPartition_le (hβ : 0 ≤ β) (f : Fields N k) :
    weightedPartition w β f ≤ weightedPartition w β (0 : Fields N k) := by
  refine Dissemination.le_zero_shift
    (polarizes_of_unshifted (weightedPartition_translate w β) fun i f => ?_)
    (weightedPartition_const w) f
  simp only [weightedPartition_halves w β i, lower_polarizeLower, upper_polarizeLower,
    lower_polarizeUpper, upper_polarizeUpper]
  exact ReflectionKernel.polarization _ hβ _ _ _ _

variable (k β) (e : Fin N) (h : ℝ)

def fieldWeight : C(Spin N, ℝ) :=
  ⟨fun s => Real.exp (h * s.val e), ((continuous_const.mul
    ((EuclideanSpace.proj e).continuous.comp continuous_subtypeVal)).rexp)⟩

theorem siteWeight_field (η : Config N k) :
    siteWeight (fieldWeight e h) η = Real.exp (h * total e η) := by
  rw [total, Finset.mul_sum, Real.exp_sum]
  rfl

theorem exp_tilt (η : Config N k) :
    Real.exp (tilt β (dyadicProjection k) e h η) * zeroFactor k β =
      shiftedWeight β 0 η * siteWeight (fieldWeight e h) η := by
  rw [shiftedWeight_zero, tilt, Real.exp_add, siteWeight_field, action, torusWeight]
  ring

variable {k β e h}

theorem exponential_bound (hβ : 0 < β) (f : Fields N k) (t : ℝ) :
    LeeYang.mean (tilt β (dyadicProjection k) e h) (fun η => Real.exp (t * pairing f η)) ≤
      Real.exp (t^2 * (energy f / β) / 2) := by
  have hz : 0 < zeroFactor k β := Real.exp_pos _
  have hp : 0 < LeeYang.partition (tilt β (dyadicProjection k) e h) :=
    LeeYang.partition_pos (continuous_tilt _ _ _ _)
  have hr (F : Config N k → ℝ) :
      (∫ η, F η * Real.exp (tilt β (dyadicProjection k) e h η) ∂LeeYang.prior _ N) *
          zeroFactor k β =
        ∫ η, F η * (shiftedWeight β 0 η * siteWeight (fieldWeight e h) η)
          ∂spinProduct N (DyadicTorus k) := by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun η => by simp only [mul_assoc, exp_tilt])
  rw [LeeYang.mean, div_le_iff₀ hp, ← mul_le_mul_iff_left₀ hz, hr]
  have h1 := hr (fun _ => 1)
  simp only [one_mul] at h1
  change _ ≤ Real.exp (t^2 * (energy f / β) / 2) *
    (∫ η, Real.exp (tilt β (dyadicProjection k) e h η) ∂LeeYang.prior _ N) * zeroFactor k β
  rw [mul_assoc, h1]
  have he : (∫ η, Real.exp (t * pairing f η) *
      (shiftedWeight β 0 η * siteWeight (fieldWeight e h) η)
        ∂spinProduct N (DyadicTorus k)) =
      weightedPartition (fieldWeight e h) β ((-t / β) • f) *
        Real.exp (t^2 * (energy f / β) / 2) := by
    rw [weightedPartition, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun η => ?_)
    have := shiftedWeight_line hβ f t η
    simp only [← mul_assoc, this]
    ring
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_left (weightedPartition_le _ hβ.le _) (Real.exp_pos _).le

theorem pairing_sq_le (hβ : 0 < β) (f : Fields N k) :
    LeeYang.mean (tilt β (dyadicProjection k) e h) (fun η => pairing f η ^ 2) ≤ energy f / β := by
  rw [← integral_fieldLaw_eq_mean]
  refine second_moment_of_exponential_bound (continuous_pairing f)
    (div_nonneg (energy_nonneg f) hβ.le) fun t => ?_
  rw [integral_fieldLaw_eq_mean]
  exact exponential_bound hβ f t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Response
end
