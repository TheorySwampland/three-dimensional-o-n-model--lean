module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow
public import UniqueCFT.Conformal.Modular.Covariance
import UniqueCFT.Analysis.Modular.Smooth
import UniqueCFT.Conformal.Modular.Generation

/-!
# Transport of the two components by one modular flow

The internal symmetry may be chosen independently of spacetime. The
Tomita automorphism theorem applies to the full local algebra. Only the
geometric motion in the first component is read from the two-point sector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Filter
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open ConformalFieldTheory.Ward (PreservesOn)
open scoped Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D U : Set (Point 2)}
    {W : JointDistribution 2 (Fin 2)} {T : ℝ → RealTest → RealTest}

/-- A single internal rotation carries the first component to the second. -/
def Exchange (J : JointField 2 E (Fin 2)) (M : VonNeumannAlgebra E) (D : Set (Point 2)) : Prop :=
  ∃ R : Motion E, R J.vacuum.val = J.vacuum.val ∧ conjugate R M = M ∧
    ∀ f, Inside D f → R (leg J 0 f) = leg J 1 f

theorem Exchange.both (he : Exchange J M D)
    (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    {t : ℝ} {f g : RealTest} (hf : Inside D f) (hg : Inside D g)
    (h₁ : motion (standard hM hM') t (leg J 0 f) = leg J 0 g) (a : Fin 2) :
    motion (standard hM hM') t (leg J a f) = leg J a g := by
  have ha : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
  rcases ha a with rfl | rfl
  · exact h₁
  obtain ⟨R, hΩ, hR, hr⟩ := he
  let S := standard hM hM'
  have heq (x : E) : x ∈ S.toClosedSubmodule ↔ R x ∈ S.toClosedSubmodule := by
    simpa only [hΩ, hR] using! localSpace_covariant R M J.vacuum.val x
  rw [← hr f hf, ← hr g hg, ← motion_covariant (S := S) (T := S) (U := R) heq, h₁]

namespace Sector

variable (A : Sector J D H)

/-- Motion in the intrinsic one-leg space for a small time interval that
may depend on the input window. -/
def Evolves (T : ℝ → RealTest → RealTest) (U : Set (Point 2)) : Prop :=
  ∀ f, Inside U f → ∀ᶠ t in 𝓝 (0 : ℝ), Inside D (T t f) ∧
    motion A.space t (A.vector f) = A.vector (T t f)

theorem preserves (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (he : Exchange J M D) (hw : J.Represents W)
    (hr : Reduces A.embed.toContinuousLinearMap A.space (standard hM hM'))
    (hu : U ⊆ D) (ht : A.Evolves T U) {n : ℕ} (l : Fin n → Fin 2) :
    PreservesOn T (W n l) U := by
  intro f hf hs
  have hf' (i) : Inside D (f i) := ⟨hf i, (hs i).trans hu⟩
  filter_upwards [eventually_all.mpr (fun i => ht (f i) ⟨hf i, hs i⟩)] with t h
  refine hp.invariant hM' ((smoothCore hM hM').automorphism t) (unitary_vacuum hM hM' t)
    hw l f (T t ∘ f) hf' (fun i => (h i).1) ?_
  intro i
  refine he.both hM hM' (t := t) (hf' i) (h i).1 ?_ (l i)
  have ha : A.embed (motion A.space t (A.vector (f i))) =
      motion (standard hM hM') t (A.embed (A.vector (f i))) := hr.motion t _
  rw [(h i).2, A.apply _ (h i).1, A.apply _ (hf' i)] at ha
  exact ha.symm

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
