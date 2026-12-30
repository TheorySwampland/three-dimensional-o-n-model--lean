module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge
public import UniqueCFT.Entropy.WordConjugation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Cover
public import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.Linarith

/-! The real physical space with one radial contraction as a fiber. Its charges are the
indecomposable parts that are orthogonal to the magnetic part. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Selection.Threshold (Fiber level band)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors fixed by a conjugation. -/
@[expose] def realPart (C : Conjugation H) : Submodule ℝ H where
  carrier := {x | C.act x = x}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := by
    change C.act (a + b) = a + b
    rw [map_add, show C.act a = a from ha, show C.act b = b from hb]
  smul_mem' c x hx := by
    change C.act (c • x) = c • x
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, show C.act x = x from hx]

/-- The real part of the inner product. -/
instance realPart_inner (C : Conjugation H) : InnerProductSpace ℝ (realPart C) where
  inner x y := (⟪x.val, y.val⟫_ℂ).re
  norm_sq_eq_re_inner x := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) x.val
    exact h.symm
  conj_inner_symm x y := by
    change (⟪y.val, x.val⟫_ℂ).re = (⟪x.val, y.val⟫_ℂ).re
    rw [← inner_conj_symm, Complex.conj_re]
  add_left x y z := by
    change (⟪x.val + y.val, z.val⟫_ℂ).re = _
    rw [inner_add_left, Complex.add_re]
  smul_left x y c := by
    change (⟪c • x.val, y.val⟫_ℂ).re = c * (⟪x.val, y.val⟫_ℂ).re
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]

omit [CompleteSpace H] in
theorem realPart_closed (C : Conjugation H) : IsClosed (realPart C : Set H) :=
  isClosed_eq C.act.continuous continuous_id

/-- A compact positive contraction that keeps the cone, with the magnetic projection m. -/
structure Heated (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) (C : Conjugation H)
    (K m : H →L[ℂ] H) : Prop where
  board : ∃ X Y, Nonempty (Board M D P X Y)
  masa : D.commutant = D
  closed : IsClosed P
  real : ∀ x ∈ P, C.act x = x
  keeps : ∀ x ∈ P, K x ∈ P
  adjoint : K.adjoint = K
  compact : IsCompactOperator K
  pos : ∀ x, x ≠ 0 → 0 < (⟪x, K x⟫_ℂ).re
  mem : m ∈ D
  idem : m * m = m
  symmetric : m.adjoint = m
  commute : Commute m K

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {C : Conjugation H}
    {K m : H →L[ℂ] H}

namespace Heated

variable (h : Heated M D P C K m)
include h

/-- An operator that keeps the cone commutes with the conjugation. -/
theorem real_keeps {A : H →L[ℂ] H} (hA : ∀ x ∈ P, A x ∈ P) (x : H) : C.act (A x) = A (C.act x) := by
  obtain ⟨X, Y, ⟨B⟩⟩ := h.board
  have h₁ : B.flat (C.push A) = B.flat A := ext_positive fun f hf => by
    have hp := (B.cone f).mpr hf
    refine B.E.injective ?_
    rw [B.flat_apply, B.flat_apply]
    change C.act (A (C.act (B.E f))) = _
    rw [h.real _ hp, h.real _ (hA _ hp)]
  have h₂ : C.push A = A := B.E.conjStarAlgEquiv.symm.injective h₁
  have h₃ : C.act (A (C.act (C.act x))) = A (C.act x) := DFunLike.congr_fun h₂ (C.act x)
  rwa [C.twice] at h₃

theorem projection_keeps {q : H →L[ℂ] H} (hq : q ∈ D) (h₁ : q * q = q) (h₂ : q.adjoint = q) : ∀ x ∈ P, q x ∈ P := by
  obtain ⟨X, Y, ⟨B⟩⟩ := h.board
  obtain ⟨s, hs, he⟩ := B.projection h.masa.ge hq h₁ h₂
  refine B.flat_keeps.mp ?_
  rw [he]
  exact cut_positive s hs

end Heated

/-- The restriction of a real operator to the real part. -/
def restrict (C : Conjugation H) (A : H →L[ℂ] H) (hA : ∀ x, C.act (A x) = A (C.act x)) :
    realPart C →L[ℝ] realPart C :=
  ((A.restrictScalars ℝ).comp (realPart C).subtypeL).codRestrict (realPart C) fun x => by
    change C.act (A x.val) = A x.val
    rw [hA, show C.act x.val = x.val from x.property]

omit [CompleteSpace H] in
theorem restrict_val (A : H →L[ℂ] H) (hA : ∀ x, C.act (A x) = A (C.act x)) (x : realPart C) :
    (restrict C A hA x).val = A x.val := by
  rfl

/-- The labels of the nonmagnetic parts are their ground vectors. -/
@[expose] def Charge (D : VonNeumannAlgebra H) (P : Set H) (K m : H →L[ℂ] H) : Type :=
  {v : H // (∃ d e, Bottom D P K v d e) ∧ m v = 0}

variable (h : Heated M D P C K m)

include h in
private theorem Heated.unique (χ ψ : Charge D P K m) (hne : ψ.property.1.choose_spec.choose χ.val ≠ 0) : χ = ψ := by
  obtain ⟨X, Y, ⟨B⟩⟩ := h.board
  exact Subtype.ext (Bottom.unique B h.masa.ge h.keeps h.adjoint χ.property.1.choose_spec.choose_spec
    ψ.property.1.choose_spec.choose_spec hne)

/-- The real part of the space as a fiber. The invariant vectors are given by a closed subspace. -/
def fiber (I : Submodule ℂ H) (hI : IsClosed (I : Set H)) : Fiber.{0, 0} where
  E := realPart C
  heat := restrict C K (h.real_keeps h.keeps)
  symmetric x y := by
    change (⟪K x.val, y.val⟫_ℂ).re = (⟪x.val, K y.val⟫_ℂ).re
    rw [← K.adjoint_inner_right, h.adjoint]
  finite Λ := by
    have : CompleteSpace (realPart C) := (realPart_closed C).completeSpace_coe
    refine band_finite (fun x y => ?_) ?_ Λ
    · change (⟪K x.val, y.val⟫_ℂ).re = (⟪x.val, K y.val⟫_ℂ).re
      rw [← K.adjoint_inner_right, h.adjoint]
    · have h₁ : IsCompactOperator fun x : realPart C => K x.val :=
        h.compact.comp_clm (realPart C).subtypeL
      exact h₁.codRestrict (V := realPart C) (fun x => (restrict C K (h.real_keeps h.keeps) x).property) (realPart_closed C)
  positive := {x | x.val ∈ P}
  closed := h.closed.preimage continuous_subtypeVal
  invariant := (I.restrictScalars ℝ).comap (realPart C).subtype
  invariant_closed := (hI.preimage (realPart C).subtypeL.continuous : IsClosed ((realPart C).subtypeL ⁻¹' (I : Set H)))
  Charge := Charge D P K m
  project χ := restrict C χ.property.1.choose_spec.choose (h.real_keeps (h.projection_keeps
    χ.property.1.choose_spec.choose_spec.mem χ.property.1.choose_spec.choose_spec.idem
    χ.property.1.choose_spec.choose_spec.adjoint))
  bottom χ := χ.property.1.choose
  ground χ := ⟨χ.val, h.real _ χ.property.1.choose_spec.choose_spec.pos⟩
  unit χ := χ.property.1.choose_spec.choose_spec.unit
  pos χ := χ.property.1.choose_spec.choose_spec.pos
  eigen χ := by
    refine Module.End.mem_eigenspace_iff.mpr (Subtype.ext ?_)
    change K χ.val = Real.exp (-χ.property.1.choose) • χ.val
    rw [χ.property.1.choose_spec.choose_spec.eigen, Complex.coe_smul]
  own χ := Subtype.ext χ.property.1.choose_spec.choose_spec.own
  other χ ψ hne := Subtype.ext (by
    by_contra h₀
    exact hne (h.unique χ ψ h₀))
  pairing χ v := by
    have hb := χ.property.1.choose_spec.choose_spec
    change (⟪χ.property.1.choose_spec.choose v.val, χ.val⟫_ℂ).re = (⟪v.val, χ.val⟫_ℂ).re
    rw [← hb.adjoint, ContinuousLinearMap.adjoint_inner_left, hb.own]
  commute χ v := Subtype.ext (DFunLike.congr_fun χ.property.1.choose_spec.choose_spec.commute.eq v.val).symm
  norm_heat χ v := χ.property.1.choose_spec.choose_spec.bound v.val
  strict χ v hv hne := χ.property.1.choose_spec.choose_spec.strict v.val hv fun h₀ => hne (Subtype.ext h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
