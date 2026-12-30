module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint
public import UniqueCFT.Entropy.Planar.Net

/-! Local algebras for an isometric realization in the finite digit
spaces. Rectangle and compact supports use the same compression.
These constructions do not depend on a temperature or a clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter Set Metric
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Plane (Framed At InRect)
open Ultra Recover
open UniqueCFT.Entropy UniqueCFT.Entropy.Planar

variable {V : Ultrafilter Index} {t : ℕ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}
    {P : Light.Patch} {D : Set ℂ} {X : operators Wave.Layer}

def readingsOn (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (S : Light.Patch → Prop) : Operators H :=
  {T | ∃ P X, S P ∧ Wave.On V P X ∧ pullback J (operator V X) = T}

theorem readingsOn_star {S : Light.Patch → Prop} {T : H →L[ℂ] H}
    (h : T ∈ readingsOn J S) : star T ∈ readingsOn J S := by
  obtain ⟨P,X,hP,hX,rfl⟩ := h
  refine ⟨P,dagger X,hP,on_adjoint hX,?_⟩
  rw [operator_adjoint V (A := X) (B := dagger X) (.of_forall fun _ => rfl),pullback_star]

def rectNet (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Set ℂ → VonNeumannAlgebra H :=
  algebra fun D => readingsOn J (InRect V t D)

def broadNet (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Set ℂ → VonNeumannAlgebra H :=
  algebra fun D => readingsOn J (At V t D)

theorem mem_rectNet (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (hp : InRect V t D P) (hx : Wave.On V P X) :
    pullback J (operator V X) ∈ rectNet t J D :=
  mem_algebra ⟨P,X,hp,hx,rfl⟩

theorem rectNet_le {T : VonNeumannAlgebra H} :
    rectNet t J D ≤ T ↔ ∀ P X, InRect V t D P → Wave.On V P X → pullback J (operator V X) ∈ T := by
  refine ⟨fun h _ _ hp hx => h (mem_rectNet J hp hx),fun h => algebra_le.mpr ?_⟩
  rintro _ ⟨P,X,hp,hx,rfl⟩
  exact h P X hp hx

theorem rectNet_mono (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Monotone (rectNet t J) :=
  fun _ _ hd => rectNet_le.mpr fun _ _ hp hx => mem_rectNet J (hp.mono hd) hx

theorem mem_broadNet (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (hp : At V t D P) (hx : Wave.On V P X) :
    pullback J (operator V X) ∈ broadNet t J D :=
  mem_algebra ⟨P,X,hp,hx,rfl⟩

theorem broadNet_le {T : VonNeumannAlgebra H} :
    broadNet t J D ≤ T ↔ ∀ P X, At V t D P → Wave.On V P X → pullback J (operator V X) ∈ T := by
  refine ⟨fun h _ _ hp hx => h (mem_broadNet J hp hx),fun h => algebra_le.mpr ?_⟩
  rintro _ ⟨P,X,hp,hx,rfl⟩
  exact h P X hp hx

theorem broadNet_mono (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) : Monotone (broadNet t J) :=
  fun _ _ hd => broadNet_le.mpr fun _ _ hp hx => mem_broadNet J (hp.mono hd) hx

theorem rectNet_le_broadNet (t : ℕ → ℝ) (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (D : Set ℂ) :
    rectNet t J D ≤ broadNet t J D :=
  rectNet_le.mpr fun _ _ hp hx => mem_broadNet J hp.at_set hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
