module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
public import QFTInfra.WightmanAxiom.JointField
public import UniqueCFT.Analysis.Modular.Algebra
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Real local magnetic fields

A bounded self-adjoint pulse with the prescribed derivative on the
common domain suffices for moving a single field through a bounded
commutant insertion. The field never acts on a commutant vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Filter Complex
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)} {a : Fin 2} {f : RealTest}

def Inside (D : Set (Point 2)) (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ D

def field (J : JointField 2 E (Fin 2)) (a : Fin 2) (f : RealTest) :=
  J.act a (JointField.complexify f)

def leg (J : JointField 2 E (Fin 2)) (a : Fin 2) (f : RealTest) : E :=
  (field J a f J.vacuum).val

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

/-- A bounded self-adjoint curve through the local algebra, differentiating
to the smeared field on the common domain. -/
def Pulses (J : JointField 2 E (Fin 2)) (M : VonNeumannAlgebra E) (D : Set (Point 2)) : Prop :=
  ∀ a f, Inside D f → ∃ A : ℝ → E →L[ℂ] E,
    (∀ t, A t ∈ M ∧ IsSelfAdjoint (A t)) ∧
    ∀ ξ : J.domain, HasDerivAt (fun t => A t ξ.val) (field J a f ξ).val 0

/-- For local exponentials take the self-adjoint sine part. -/
theorem Pulses.of_unitary (h : ∀ a f, Inside D f → ∃ V : ℝ → E →L[ℂ] E,
    (∀ t, V t ∈ M ∧ star (V t) = V (-t)) ∧
    ∀ ξ : J.domain, HasDerivAt (fun t => V t ξ.val) (I • (field J a f ξ).val) 0) :
    Pulses J M D := by
  intro a f hf
  obtain ⟨V, hv, hd⟩ := h a f hf
  refine ⟨fun t => (-I / 2) • (V t - V (-t)), fun t => ⟨?_, ?_⟩, ?_⟩
  · exact M.toStarSubalgebra.smul_mem (sub_mem (hv t).1 (hv (-t)).1) _
  · rw [IsSelfAdjoint, star_smul, star_sub, (hv t).2, (hv (-t)).2, neg_neg,
      ← neg_sub (V t), smul_neg, ← neg_smul]
    simp [neg_div]
  · intro ξ
    have hr : HasDerivAt (fun t => V (-t) ξ.val) (-(I • (field J a f ξ).val)) 0 := by
      have h₀ : HasDerivAt (fun t => V t ξ.val) (I • (field J a f ξ).val) (-(0 : ℝ)) := by
        rw [neg_zero]
        exact hd ξ
      simpa only [Function.comp_def, neg_smul, one_smul] using
        h₀.scomp (0 : ℝ) (HasDerivAt.neg (hasDerivAt_id' (0 : ℝ)))
    have ht := ((hd ξ).sub hr).const_smul (-I / 2)
    rw [sub_neg_eq_add, ← add_smul, ← mul_smul,
      show -I / 2 * (I + I) = 1 by rw [← two_mul]; field_simp; simp, one_smul] at ht
    exact ht

theorem Pulses.leg_mem (h : Pulses J M D) (a : Fin 2) (hf : Inside D f) :
    leg J a f ∈ localSpace M J.vacuum.val := by
  obtain ⟨A, ha, hd⟩ := h a f hf
  let L := localSpace M J.vacuum.val
  have hm (t : ℝ) : A t J.vacuum.val ∈ L := selfAdjoint_mem (ha t).1 (ha t).2 _
  refine L.isClosed.mem_of_tendsto (hd J.vacuum).tendsto_slope_zero ?_
  exact Eventually.of_forall fun t => L.smul_mem t⁻¹ (L.sub_mem (hm _) (hm _))

/-- The weak matrix-element identity needs only the two derivatives at
the vacuum and at the vector to its right. -/
theorem Pulses.move (h : Pulses J M D) (a : Fin 2) (hf : Inside D f)
    {Q : E →L[ℂ] E} (hQ : Q ∈ M.commutant) (ξ : J.domain) :
    ⟪Q J.vacuum.val, (field J a f ξ).val⟫_ℂ = ⟪Q (leg J a f), ξ.val⟫_ℂ := by
  obtain ⟨A, ha, hd⟩ := h a f hf
  have he (t : ℝ) : ⟪Q J.vacuum.val, A t ξ.val⟫_ℂ =
      ⟪Q (A t J.vacuum.val), ξ.val⟫_ℂ := by
    rw [← (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha t).2).apply_clm,
      ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.mp hQ _ (ha t).1]
    rfl
  have hl := HasDerivAt.inner ℂ (hasDerivAt_const (0 : ℝ) (Q J.vacuum.val)) (hd ξ)
  have hr := HasDerivAt.inner ℂ
    ((Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd J.vacuum))
    (hasDerivAt_const (0 : ℝ) ξ.val)
  simp only [he, inner_zero_left, inner_zero_right, add_zero, zero_add] at hl hr
  exact hl.unique hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
