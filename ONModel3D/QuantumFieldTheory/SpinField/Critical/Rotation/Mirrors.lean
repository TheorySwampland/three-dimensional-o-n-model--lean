module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.MirrorWord
public import NonzeroQFT.HankelMirrorVolume
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfInput
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Coordinate and both diagonal mirrors for the same labelled limit.
The positivity and boundedness inputs are shared by all three families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    reflectSite diagonalSite negativeDiagonalSite negativeDiagonalSite_apply)
open Reconstruction

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {m : FieldMirror} {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

theorem MirrorState.of_reflection {T : Site → Site} {S : Set Site}
    (he : ⇑m.site = T) (hh : ∀ x, 0 < m.height x → x ∈ S)
    (hm : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ T) ν.toMeasure ν.toMeasure)
    (hp : ReflectionPositive ν.toMeasure S T) : MirrorState ν m := by
  constructor
  · rwa [he]
  · rw [he]
    exact fun A hA hsub => hp A hA fun x hx => hh x (hsub hx)

theorem MirrorState.axis (h : IsReflectionPositiveState ν.toMeasure) (i : Fin 3) :
    MirrorState ν (coordinateFieldMirror i) := by
  refine of_reflection ?_ ?_ (HasCubicSymmetry.axis h.cubic h.stationary i 0) (h.axis i 0)
  · change ⇑(reflectSite i) = axisReflection i 0
    funext x
    simp [axisReflection,reflectSite]
  · intro x hx
    change 0 < x i at hx
    change 0 ≤ 2 * x i
    omega

theorem MirrorState.diagonal (h : IsReflectionPositiveState ν.toMeasure)
    (i j : Fin 3) (hij : i ≠ j) : MirrorState ν (diagonalFieldMirror i j hij) := by
  refine of_reflection ?_ ?_
    (HasCubicSymmetry.diagonal h.cubic h.stationary i j hij (-1) (.inr rfl) 0)
    (h.diagonal i j hij (-1) (.inr rfl) 0)
  · change ⇑(diagonalSite i j) = diagonalReflection i j (-1) 0
    funext x k
    by_cases hi : k = i
    · subst k
      simp [diagonalSite,diagonalReflection]
    by_cases hj : k = j
    · subst k
      simp [diagonalSite,diagonalReflection,hi]
    simp [diagonalSite,diagonalReflection,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  · intro x hx
    change 0 < x i - x j at hx
    change 0 ≤ x i + -1 * x j
    omega

theorem MirrorState.negativeDiagonal (h : IsReflectionPositiveState ν.toMeasure)
    (i j : Fin 3) (hij : i ≠ j) : MirrorState ν (negativeDiagonalFieldMirror i j hij) := by
  refine of_reflection ?_ ?_
    (HasCubicSymmetry.diagonal h.cubic h.stationary i j hij 1 (.inl rfl) 0)
    (h.diagonal i j hij 1 (.inl rfl) 0)
  · change ⇑(negativeDiagonalSite i j) = diagonalReflection i j 1 0
    funext x k
    simp [negativeDiagonalSite_apply i j hij,diagonalReflection]
  · intro x hx
    change 0 < x i + x j at hx
    change 0 ≤ x i + 1 * x j
    omega

abbrev Reflected (M : MomentFamily N) (m : FieldMirror) :=
  ReflectedSpace M m.reflect (half m)

theorem MirrorState.space (hm : MirrorState ν m) (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) : Reflected M m :=
  ReflectedSpace.of_joint h ht hp he ha m.reflect_involutive (hm.form h)

/-- The three reflected spaces needed for one coordinate energy cone.
Each reflected form uses the original moment family. -/
structure JointMirrors (M : MomentFamily N) : Prop where
  axis : ∀ i, Reflected M (coordinateFieldMirror i)
  diagonal : ∀ i j hij, Reflected M (diagonalFieldMirror i j hij)
  negativeDiagonal : ∀ i j hij, Reflected M (negativeDiagonalFieldMirror i j hij)

theorem JointMirrors.of_joint (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) : JointMirrors M :=
  ⟨fun i => (MirrorState.axis hr i).space h hr.stationary hp he ha,
    fun i j hij => (MirrorState.diagonal hr i j hij).space h hr.stationary hp he ha,
    fun i j hij => (MirrorState.negativeDiagonal hr i j hij).space h hr.stationary hp he ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
