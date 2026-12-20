module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignBlock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! The planar reference spin is split into squared amplitude and two
signs. Its amplitude law is used as a pushforward, with no need for a
choice of density. The sign orbit includes the correct multiplicities
when one of the coordinates vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison

open MeasureTheory StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

theorem planar_squares (z : Spin 2) : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := by
  have he : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
  have h := (EuclideanSpace.real_norm_sq_eq z.val).symm
  rw [he,one_pow] at h
  change (∑ i : Fin 2, z.val i ^ 2) = 1 at h
  rwa [Fin.sum_univ_two] at h

def squaredAmplitude (z : Spin 2) : I :=
  ⟨z.val 0 ^ 2,sq_nonneg _,by linarith only [planar_squares z,sq_nonneg (z.val 1)]⟩

theorem continuous_squaredAmplitude : Continuous squaredAmplitude :=
  (((EuclideanSpace.proj (0 : Fin (2 : ℕ+))).continuous.comp
    (continuous_subtypeVal (p := fun x : SpinSpace 2 => x ∈ Metric.sphere 0 1))).pow 2).subtype_mk _

def amplitudePrior : Measure I := (sphereLaw 2).map squaredAmplitude

instance : IsProbabilityMeasure amplitudePrior :=
  (Measure.isProbabilityMeasure_map_iff continuous_squaredAmplitude.aemeasurable).mpr inferInstance

variable {V : Type}

def squaredField (η : V → Spin 2) : V → I := squaredAmplitude ∘ η

theorem squaredField_preserving (V : Type) [Fintype V] :
    MeasurePreserving (squaredField (V := V)) (spinProduct 2 V) (Measure.pi fun _ => amplitudePrior) :=
  measurePreserving_pi _ _ (f := fun _ => squaredAmplitude)
    (fun _ => ⟨continuous_squaredAmplitude.measurable,rfl⟩)

theorem radius_squaredField (η : V → Spin 2) (i : V) :
    radius (squaredField η) i = |(η i).val 0| := Real.sqrt_sq_eq_abs _

theorem radius_otherField (η : V → Spin 2) (i : V) :
    radius (otherBlock (squaredField η)) i = |(η i).val 1| := by
  change Real.sqrt (unitInterval.symm (squaredAmplitude (η i))).val = _
  rw [unitInterval.coe_symm_eq,squaredAmplitude]
  simp only
  rw [show 1 - (η i).val 0 ^ 2 = (η i).val 1 ^ 2 by linarith only [planar_squares (η i)],
    Real.sqrt_sq_eq_abs]

def bySign (b : Bool) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if b then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem bySign_apply (b : Bool) (r : ℝ) : bySign b r = r * sign b := by
  cases b <;> simp [bySign,sign]

def planarSigns (b c : Bool) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => bySign (if i = 0 then b else c)

theorem planarSigns_first (b c : Bool) (z : Spin 2) :
    (rotateSpin (planarSigns b c) z).val 0 = z.val 0 * sign b :=
  bySign_apply b _

theorem planarSigns_second (b c : Bool) (z : Spin 2) :
    (rotateSpin (planarSigns b c) z).val 1 = z.val 1 * sign c :=
  bySign_apply c _

def adjustSign (x : ℝ) : Equiv.Perm Bool :=
  if x < 0 then Equiv.swap false true else Equiv.refl Bool

theorem adjustSign_apply (x : ℝ) (b : Bool) : |x| * sign b = x * sign (adjustSign x b) := by
  by_cases hx : x < 0
  · cases b <;> simp [adjustSign,hx,abs_of_neg hx,sign]
  · simp [adjustSign,hx,abs_of_nonneg (not_lt.mp hx)]

def signAction (u v : V → Bool) : (V → Spin 2) ≃ₜ (V → Spin 2) :=
  Homeomorph.piCongrRight fun i => rotateSpin (planarSigns (u i) (v i))

theorem signAction_preserving [Fintype V] (u v : V → Bool) :
    MeasurePreserving (signAction u v) (spinProduct 2 V) (spinProduct 2 V) :=
  measurePreserving_pi _ _ (f := fun i => rotateSpin (planarSigns (u i) (v i)))
    (fun _ => rotateSpin_measurePreserving _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialComparison
end
