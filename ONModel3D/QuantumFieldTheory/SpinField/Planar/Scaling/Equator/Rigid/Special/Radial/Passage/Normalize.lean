module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Implements
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Weak commutators at single insertions normalize the physical current
as soon as their products with positive time gaps span the magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} {α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H}
    {g : Germ R heat (Fin 3)} {A B : ℝ → VonNeumannAlgebra H} {V : Motion H} {Ω : H}
    {M : Set H} {X : α → H → H}

/-- The span of all words separated from the plane and from each other. -/
def words (heat : ℝ → H →L[ℂ] H) (X : α → H → H) (Ω : H) : Submodule ℂ H :=
  Submodule.span ℂ {w | ∃ a > 0, ∃ v, Chain heat X Ω v ∧ heat a v = w}

theorem normalized (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v)) (hc : Clock (time R) heat)
    (hr : g.Real) (ho : g.order = 3)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hheat : ∀ a, 0 < a → heat a Ω = Ω)
    (d : Dilation g A Ω V 2) (hO : ∀ {r s}, 0 < r → r ≤ s → A r ≤ A s)
    (hm : Ω ∈ M) (hx : ∀ k, ∀ v ∈ M, ∀ a > 0, X k (heat a v) ∈ M)
    (hward : ∀ r (h : 0 < r) k, Responds (g.heated hR hT) hc (expanding r h) M (X k))
    (hspan : M ⊆ (words heat X Ω).topologicalClosure) :
    g.Normalized hR hT hc Ω A B M := by
  intro hL i Z hZ hz hdef
  let S := {w : orbit (time R) | ∃ a > 0, ∃ v, Chain heat X Ω v ∧ heat a v = w.val}
  have hsub : words heat X Ω ≤ Submodule.span ℂ (Subtype.val '' S) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,ha,v,hv,rfl⟩
    exact Submodule.subset_span ⟨⟨_,hc.regular _ ha v⟩,⟨a,ha,v,hv,rfl⟩,rfl⟩
  refine neutral_at hL d hO (S := S) hZ ?_
    (fun w _ => energy_symmetric hL.group.zero w.property (smooth_orbit hZ (fixed_orbit hL.fixed)))
    ((Submodule.topologicalClosure_mono hsub) (hspan hdef))
  rintro w ⟨a,ha,v,hv,he⟩
  have heq : w = ⟨_,hc.regular _ ha v⟩ := Subtype.ext he.symm
  rw [heq]
  have hl := (chain_limit (g.heated hR hT) hc hL.group hsym (heated_real g hR hT hr)
    (series d hR hT hc ho i.property) hL.fixed hheat
    (expanding_vacuum d hR hT hc hL.fixed i.property) hm hx (hward _ i.property) hv).2
    (Z Ω) hz a ha 0
  rw [ite_eq_left rfl] at hl
  simpa only [Function.comp_def,inner_conj_symm] using!
    (Complex.continuous_conj.tendsto _).comp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
