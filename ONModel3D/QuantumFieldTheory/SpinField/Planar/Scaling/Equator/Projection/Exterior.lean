module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Pulse
import Mathlib.Tactic.Ring

/-!
# Spacelike one-leg partners of local Hermitian words

Only the joint field domain is used to move the outside insertion.
Complex tests are allowed in the local word, and the order reversal
is kept in the Hermitian combination.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Complex ClosedSubmodule
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D : Set (Point 2)} {f : RealTest}

def exterior (D : Set (Point 2)) : Set (Point 2) :=
  {x | ∀ y ∈ D, Spacelike (y - x)}

/-- The real span consists of the formal self-adjoint polynomial vectors. -/
def trials (J : JointField 2 E (Fin 2)) (D : Set (Point 2)) : Set E :=
  {x | ∃ w, JointField.IsLocalWord D w ∧ ∃ c : ℂ,
    x = c • J.vector w + conj c • J.vector (J.starWord w)}

theorem symplectic_of_trials {P : Set E} {L : ClosedSubmodule ℝ E}
    (hd : (L : Set E) ⊆ closure (Submodule.span ℝ P : Set E))
    {x : E} (h : ∀ y ∈ P, (⟪y, x⟫_ℂ).im = 0) : x ∈ L.symplComp := by
  refine mem_symplComp_iff.mpr fun y hy => ?_
  have hc : IsClosed {z : E | (⟪z, x⟫_ℂ).im = 0} := isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc (hd hy)
  intro z hz
  change z ∈ Submodule.span ℝ P at hz
  change (⟪z, x⟫_ℂ).im = 0
  induction hz using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add _ _ _ _ ha hb => simp only [inner_add_left, add_im, ha, hb, add_zero]
  | smul c _ _ ha =>
    rw [← Complex.coe_smul, inner_smul_left, conj_ofReal, mul_im, ofReal_im, ha]
    ring

private theorem adjoint_word (hr : J.IsRegular) (w : List (JointField.Letter 2 (Fin 2)))
    (u v : J.domain) :
    ⟪(J.word w u).val, v.val⟫_ℂ = ⟪u.val, (J.word (J.starWord w) v).val⟫_ℂ := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [show J.word (a :: w) u = J.act a.1 a.2 (J.word w u) from rfl,
      hr.adjoint, ih]
    simp only [JointField.starWord, JointField.word, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]
    rfl

private theorem commute_word (hl : J.IsLocal)
    {w : List (JointField.Letter 2 (Fin 2))} (hw : JointField.IsLocalWord D w)
    (hf : Inside (exterior D) f) (u : J.domain) :
    J.word w (field J 0 f u) = field J 0 f (J.word w u) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change J.act a.1 a.2 (J.word w (field J 0 f u)) = field J 0 f (J.act a.1 a.2 (J.word w u))
    rw [ih (fun b hb => hw b (List.mem_cons_of_mem a hb))]
    refine hl _ _ _ _ ?_ _
    intro y hy x hx
    have hx' : x ∈ tsupport ⇑f :=
      tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f hx
    exact hf.2 hx' y ((hw a List.mem_cons_self).2 hy)

theorem spacelike_trial (hr : J.IsRegular) (hl : J.IsLocal) (ha : J.adjoint 0 = 0)
    (hf : Inside (exterior D) f) (y : E) (hy : y ∈ trials J D) :
    (⟪y, leg J 0 f⟫_ℂ).im = 0 := by
  obtain ⟨w, hw, c, rfl⟩ := hy
  have hre : JointField.conjugate (JointField.complexify f) = JointField.complexify f := by
    exact SchwartzMap.ext fun x => Complex.conj_ofReal (f x)
  have h : ⟪J.vector w, leg J 0 f⟫_ℂ = ⟪leg J 0 f, J.vector (J.starWord w)⟫_ℂ := by
    have h₁ := adjoint_word hr w (field J 0 f J.vacuum) J.vacuum
    rw [commute_word hl hw hf, field, hr.adjoint, ha, hre] at h₁
    exact h₁
  rw [inner_add_left, inner_smul_left, inner_smul_left, h, ← inner_conj_symm (leg J 0 f)]
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_im, Complex.conj_re]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
