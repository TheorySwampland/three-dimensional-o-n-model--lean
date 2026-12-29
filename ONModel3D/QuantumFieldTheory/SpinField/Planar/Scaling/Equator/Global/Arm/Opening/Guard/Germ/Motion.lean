module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rigid motions of the magnetic field

A rigid motion of space acts on the field by moving the tests. The action on
the field preserves the law and carries the information of a region to the
information of its preimage. Identities between products of motions are read
off from their action on points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation Matrix
open Scaling.FirstZero (RegularLaw)
open Scaling.Transformation.Similarity (rigid rigid_apply rigid_compact rigid_law)
open Recovery.Strong.Magnetic (info info_le Window record evaluate)
open QFTInfra.WightmanAxiom (JointDistribution)

variable {μ : FieldLaw 2} {U V : Set (Point 2)} {X : Field 2 → ℝ}

/-- An orthogonal matrix followed by a translation. -/
structure Move where
  matrix : Matrix (Fin 3) (Fin 3) ℝ
  orthogonal : matrix.transpose * matrix = 1
  vector : Point 2

namespace Move

variable (g h k : Move)

def point (x : Point 2) : Point 2 := g.matrix.mulVec x + g.vector

/-- The field read on the moved tests. -/
def act (ω : Field 2) : Field 2 := ω.comp (rigid g.matrix g.orthogonal g.vector)

theorem continuous_point : Continuous g.point :=
  (Continuous.matrix_mulVec continuous_const continuous_id).add continuous_const

theorem continuous_act : Continuous g.act :=
  ((rigid g.matrix g.orthogonal g.vector).precomp ℝ).continuous

theorem act_apply (ω : Field 2) (f : SpinTest 2) :
    g.act ω f = ω (rigid g.matrix g.orthogonal g.vector f) := rfl

variable {g h k}

theorem act_eq (he : ∀ x, g.point x = h.point x) (ω : Field 2) : g.act ω = h.act ω := by
  refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
  exact (rigid_apply _ _ _ f x).trans ((congrArg f (he x)).trans (rigid_apply _ _ _ f x).symm)

theorem act_act (he : ∀ x, g.point (h.point x) = k.point x) (ω : Field 2) :
    g.act (h.act ω) = k.act ω := by
  refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
  exact (rigid_apply _ _ _ _ x).trans ((rigid_apply _ _ _ f _).trans
    ((congrArg f (he x)).trans (rigid_apply _ _ _ f x).symm))

theorem act_local (hX : Measurable[info U] X) (hs : ∀ x, g.point x ∈ U → x ∈ V) :
    Measurable[info V] fun ω => X (g.act ω) := by
  obtain ⟨F, hF, rfl⟩ := hX.exists_eq_measurable_comp
  let _ : MeasurableSpace (Field 2) := info V
  refine hF.comp (f := fun ω => record U (g.act ω)) (Measurable.of_eval fun f => ?_)
  refine evaluate (rigid_compact _ _ _ f.property.1) ?_
  have he : ⇑(rigid g.matrix g.orthogonal g.vector f.val) = ⇑f.val ∘ g.point :=
    funext fun x => rigid_apply _ _ _ _ x
  intro x hx
  have hx' : x ∈ tsupport (⇑f.val ∘ g.point) := he ▸ hx
  exact hs x (f.property.2 (tsupport_comp_subset_preimage ⇑f.val g.continuous_point hx'))

theorem preserving {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (hm : RegularLaw μ) (hw : Reconstructs μ M W) (g : Move) :
    MeasurePreserving g.act μ.toMeasure μ.toMeasure :=
  ⟨g.continuous_act.measurable, congrArg ProbabilityMeasure.toMeasure
    (rigid_law g.matrix g.orthogonal g.vector hm hw)⟩

end Move

/-- The translation of points by a vector. -/
def shift (v : Point 2) : Move := ⟨1, by rw [transpose_one, one_mul], v⟩

/-- The reflection of one coordinate. -/
def mirror (i : Fin 3) : Move where
  matrix := Matrix.diagonal fun j => if j = i then -1 else 1
  orthogonal := by
    rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg _ (funext fun j => ?_)
    by_cases h : j = i <;> simp [h]
  vector := 0

/-- The rotation about the last axis. -/
def turn (θ : ℝ) : Move where
  matrix := !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]
  orthogonal := by
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith only [h]
  vector := 0

@[simp] theorem shift_point (v x : Point 2) : (shift v).point x = x + v := by
  simp [Move.point, shift]

theorem mirror_point (i j : Fin 3) (x : Point 2) :
    (mirror i).point x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [Move.point, mirror, mulVec_diagonal, h]

theorem turn_point (θ : ℝ) (x : Point 2) : (turn θ).point x =
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] := by
  ext i
  fin_cases i <;> simp [Move.point, turn, dotProduct, Fin.sum_univ_three]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
