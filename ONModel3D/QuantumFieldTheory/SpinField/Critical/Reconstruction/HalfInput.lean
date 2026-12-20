module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfContinuity
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ClusterForm
public import NonzeroQFT.RegularityNativeMirror

/-! The uniform displacement bound is already supplied by joint
convergence on the selected mesh. In particular it is available before
rotational covariance, for each of the lattice reflection planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply)

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {a : ℕ → Spacing} {L : Filter (ℕ × ℕ)}

theorem boundedProducts_of_joint (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) : BoundedProducts M := by
  intro n m l q f g
  refine ⟨4 * Real.sqrt (wordSquare M l f * wordSquare M q g) + ‖M n l f * M m q g‖,
    fun v => ?_⟩
  exact (norm_le_norm_sub_add _ (M n l f * M m q g)).trans
    (add_le_add_left (h.clusterGap_le ht hp he ha l q f g v) _)

theorem ReflectedSpace.of_joint (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a)
    (hr : Function.Involutive R) (hq : PositiveForm M R P) : ReflectedSpace M R P :=
  ⟨hq,hr,fun _ => h.translation ht hp he ha,boundedProducts_of_joint h ht hp he ha⟩

def timeMirror : Mirror := (coordinateFieldMirror 0).reflect

theorem timeMirror_apply (x : Point 2) : timeMirror x = timeReflection 2 x := by
  ext i
  rw [timeMirror,coordinateFieldMirror_reflect_apply]
  by_cases hi : i = 0 <;> simp [timeReflection,hi]

theorem timeMirror_involutive : Function.Involutive timeMirror := by
  intro x
  ext i
  by_cases hi : i = 0 <;> simp [timeMirror_apply,timeReflection,hi]

theorem time_admissible {v : Point 2} (hv : 0 ≤ v 0) :
    Admissible (orderedPositiveTimeRegion 2) v := by
  intro n x hx i
  exact ⟨add_pos_of_pos_of_nonneg (hx i).1 hv, fun j hij => add_lt_add_left ((hx i).2 j hij) _⟩

def timeOffset (v : Point 2) (hv : 0 ≤ v 0) :
    offsets timeMirror (orderedPositiveTimeRegion 2) :=
  ⟨v,time_admissible hv,time_admissible (by simpa [timeMirror_apply,timeReflection] using hv)⟩

theorem time_positive (h : JointReflectionPositive M) :
    PositiveForm M timeMirror (orderedPositiveTimeRegion 2) := by
  intro k n l f hf g hg
  apply h k n l f hf g
  intro i j x
  simpa only [timeMirror_apply] using hg i j x

theorem translation_of_os (h : IsOSMultiplet M) : TranslationInvariant M := by
  intro n l v f g hfg
  apply h.euclidean n l 1 v (by simp)
  intro x
  simpa only [Matrix.one_mulVec] using hfg x

theorem ReflectedSpace.of_os (h : IsOSMultiplet M) (hb : BoundedProducts M) :
    ReflectedSpace M timeMirror (orderedPositiveTimeRegion 2) :=
  ⟨time_positive h.positive,timeMirror_involutive,translation_of_os h,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
