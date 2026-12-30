module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Dual

/-! The properties of the magnetic stabilizer used to identify the spectral
subspaces of the radial contraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Equator.Rigid.Special.Axis.MagneticNet.Charge
open scoped ComplexConjugate
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}

structure Model (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (Ω : H)
    (J : Conjugation H) (K m : H →L[ℂ] H) (j : E →ₗᵢ[ℂ] H) : Prop where
  ambient : Ambient Ω M
  magnetic : Magnetic Ω M j D
  frames : Frames Ω M j D
  range : ∀ x, m x = x ↔ x ∈ Set.range j
  mirror : ∀ u : stabilizer M j, ∀ x, J.act (u.val x) = u.val (J.act x)
  radial : ∀ u : stabilizer M j, ∀ x, u.val (K x) = K (u.val x)
  reducing : ∀ q ∈ D, IsStarProjection q → Commute q K →
    ∀ B : Set ℂ, Bornology.IsBounded B → ∀ X ∈ M B,
      (∀ u : stabilizer M j, u.val.conjStarAlgEquiv X = X) → Commute q X
  independent : ∃ B : Set ℂ, IsOpen B ∧ B.Nonempty ∧ Bornology.IsBounded B ∧
    ∀ X ∈ M (disc 1), ∀ Y ∈ M B, X (Y Ω) = 0 → X = 0 ∨ Y = 0

namespace Model

variable (a : Model M D Ω J K m j)

include a

theorem abelian (u v : stabilizer M j) : Commute u.val v.val :=
  a.magnetic.commutes a.ambient u v

theorem compact (x : H) : IsCompact (closure (Set.range fun u : stabilizer M j => u.val x)) :=
  a.magnetic.orbit a.ambient x

theorem fixed (u : stabilizer M j) : u.val Ω = Ω := a.magnetic.fixed u.property

theorem span : MagneticSpan D Ω m := fun x => by rw [a.magnetic.span,a.range]

theorem invariant (x) : (∀ u : stabilizer M j, u.val x = x) ↔ m x = x :=
  (a.magnetic.fixed_iff a.ambient a.frames x).trans (a.range x).symm

theorem standard {A : Set ℂ} (ho : IsOpen A) (hn : A.Nonempty) (hb : Bornology.IsBounded A) :
    StandardAt (M A) Ω :=
  ⟨a.ambient.cyclic _ ho hn,(a.ambient.cyclic (closure A)ᶜ isClosed_closure.isOpen_compl
    (Set.nonempty_compl.mpr hb.isCompact_closure.ne_univ)).mono
      (a.ambient.localize ho (disjoint_compl_left.mono_right subset_closure))⟩

theorem dense : Dense (Submodule.span ℂ (eig (stabilizer M j)) : Set H) :=
  dense_eig _ a.abelian a.compact

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
