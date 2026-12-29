module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Closed spans of operator images in a complex Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed complex linear span of a set of vectors. -/
def closed (S : Set H) : Submodule ℂ H :=
  (Submodule.span ℂ S).topologicalClosure

/-- The vectors obtained by applying one operator in (A) to one vector in (S). -/
def applied (A : Set (H →L[ℂ] H)) (S : Set H) : Set H :=
  {x | ∃ a ∈ A, ∃ y ∈ S, a y = x}

private theorem mem_closed {S : Set H} {x : H} (hx : x ∈ S) : x ∈ closed S :=
  (Submodule.span ℂ S).le_topologicalClosure (Submodule.subset_span hx)

private theorem closed_mono {S T : Set H} (h : S ⊆ T) : closed S ≤ closed T :=
  Submodule.topologicalClosure_mono (Submodule.span_mono h)

private theorem apply_closed {B : Set (H →L[ℂ] H)} {S : Set H} {b : H →L[ℂ] H}
    (hb : b ∈ B) {x : H} (hx : x ∈ closed S) : b x ∈ closed (applied B S) := by
  have hMap : (Submodule.span ℂ S).map b.toLinearMap ≤ Submodule.span ℂ (applied B S) := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨b, hb, y, hy, rfl⟩
  exact Submodule.topologicalClosure_mono hMap
    ((Submodule.span ℂ S).topologicalClosure_map b (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))

private theorem orthogonal_closed {S : Set H} {v : H}
    (h : ∀ x ∈ S, inner ℂ x v = 0) : v ∈ (closed S)ᗮ := by
  have hEq : Set.EqOn (innerSL ℂ v) (0 : H →L[ℂ] ℂ) S := by
    intro x hx
    change inner ℂ v x = 0
    rw [← inner_conj_symm v x, h x hx, map_zero]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  have hSet : (closed S : Set H) = closure (Submodule.span ℂ S : Set H) :=
    (Submodule.span ℂ S).topologicalClosure_coe
  exact ContinuousLinearMap.eqOn_closure_span hEq (hSet ▸ hx)

/-- The pairing identity moves every orthogonal remainder away from the first
closed span, leaving only images of the common one-sided span. -/
theorem meet [CompleteSpace H] {A B : Set (H →L[ℂ] H)} {X Y Z : Set H}
    (hsub : applied A Z ⊆ X) (hsub' : applied B (applied A Z) ⊆ applied A Y)
    (hpair : ∀ a ∈ A, ∀ b ∈ B, ∀ y ∈ Y, ∃ z ∈ Z, ∀ x ∈ X,
      inner ℂ (b x) (a y) = inner ℂ x (a z))
    {v : H} (h₁ : v ∈ closed (applied A Y)) (h₂ : v ∈ closed (applied B X)) :
    v ∈ closed (applied B (applied A Z)) := by
  let K := closed (applied A Z)
  let T := closed (applied B (applied A Z))
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let : CompleteSpace T := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  have hK : K ≤ closed X := closed_mono hsub
  have hT₁ : T ≤ closed (applied A Y) := closed_mono hsub'
  have hT₂ : T ≤ closed (applied B X) := closed_mono (by
    rintro _ ⟨b, hb, x, hx, rfl⟩
    exact ⟨b, hb, x, hsub hx, rfl⟩)
  let r := v - T.starProjection v
  have hpT : T.starProjection v ∈ T := (T.orthogonalProjectionOnto v).property
  have hrT : r ∈ Tᗮ := T.sub_starProjection_mem_orthogonal v
  have hr₁ : r ∈ closed (applied A Y) := (closed _).sub_mem h₁ (hT₁ hpT)
  have hr₂ : r ∈ closed (applied B X) := (closed _).sub_mem h₂ (hT₂ hpT)
  have hrPerp : r ∈ (closed (applied B X))ᗮ := by
    apply orthogonal_closed
    rintro _ ⟨b, hb, x, hx, rfl⟩
    let p := K.starProjection x
    have hpK : p ∈ K := (K.orthogonalProjectionOnto x).property
    have hbpT : b p ∈ T := apply_closed hb hpK
    have hdK : x - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hdX : x - p ∈ closed X := (closed X).sub_mem (mem_closed hx) (hK hpK)
    have hRem : b (x - p) ∈ (closed (applied A Y))ᗮ := by
      apply orthogonal_closed
      rintro _ ⟨a, ha, y, hy, rfl⟩
      obtain ⟨z, hz, hEq⟩ := hpair a ha b hb y hy
      have hAdj : b.adjoint (a y) - a z ∈ (closed X)ᗮ := orthogonal_closed fun u hu => by
        rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, hEq u hu, sub_self]
      have hAz : a z ∈ K := mem_closed ⟨a, ha, z, hz, rfl⟩
      have hZero := (Submodule.mem_orthogonal _ _).mp hAdj (x - p) hdX
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
        (Submodule.mem_orthogonal' _ _).mp hdK (a z) hAz, sub_zero] at hZero
      rw [← inner_conj_symm (a y), hZero, map_zero]
    rw [show b x = b (x - p) + b p by rw [← map_add, sub_add_cancel], inner_add_left,
      (Submodule.mem_orthogonal' _ _).mp hRem r hr₁,
      (Submodule.mem_orthogonal _ _).mp hrT (b p) hbpT, add_zero]
  have hr : r = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hrPerp r hr₂)
  exact (sub_eq_zero.mp hr) ▸ hpT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
end
