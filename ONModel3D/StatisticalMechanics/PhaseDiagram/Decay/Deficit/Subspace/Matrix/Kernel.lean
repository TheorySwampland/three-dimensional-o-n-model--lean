module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Cost

/-! The cross-cumulant operator bound with the gain of every dyadic slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Table.Partition

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b B c : ℝ} {R r k f n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Band

variable (D : Band M k b T l)

theorem active_high (t : Fin n → Fin f) (u) (hu : u ∈ D.selected t) :
    High (origin p) (D.preSide (t u)) k (9*b) (D.before (t u)) ∧
      8*D.preSide (t u) ≤ M.g :=
  D.high_before _ (mem_filter.mp hu).2

theorem inactive_id (t : Fin n → Fin f) (u) (hu : u ∉ D.selected t) :
    D.preSide (t u) = 1 ∧ D.before (t u) = diagonal :=
  D.identity_before _ fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem pre_bound (h : Control i j ν M k b c B) (t : Fin n → Fin f) (hn : n ≤ 4*r)
    (s : Fin n → Prop) [DecidablePred s] (hs : ∃ u, s u) (hs' : ∃ u, ¬ s u) :
    Bound (bend s (act (fun u => matrix M.box (D.before (t u)))
      (Tensor.joint (state ν.toMeasure) (scaled i j ν R M.box)))) (D.preCost B c t) := by
  have hh := (h n (by have := degree_two hs hs'; omega) hn _ _ _
    (D.active_high t) (D.inactive_id t)).1 s hs hs'
  let e : ↥M.box → ↥(front₀ p 0 R R) := fun x => ⟨x.val, M.box_subset x.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun x : ↥(front₀ p 0 R R) => x.val) h)
  refine bend_restrict (Equiv.refl _) s (fun _ => e) (fun _ => he) (fun x => ?_) hh
  exact rows_eq_act (fun u => D.before_support (t u))
    (Tensor.joint (state ν.toMeasure) (signalAt i j ν R)) x

theorem finite_bound (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) (t : Fin n → Fin f) (hn : n ≤ 4*r)
    (s : Fin n → Prop) [DecidablePred s] (hs : ∃ u, s u) (hs' : ∃ u, ¬ s u) :
    Bound (bend s (act (fun u => matrix M.box (D.masked (t u)))
      (Tensor.joint (state ν.toMeasure) (scaled i j ν R M.box)))) (∏ u, D.price B c (t u)) := by
  rw [D.act_split]
  exact (bound_act (fun u => D.after_bound hb (t u)) s
    (D.pre_bound h t hn s hs hs')).mono (D.trade hb hc hr t)

/-- The cost of every cross cumulant after the row actions, for an arbitrary
subset of the two columns and its own row and column splitting. -/
theorem joint_bound (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) {J : Type} [DecidableEq J] [Fintype J]
    (t : J → Fin f) (hn : Fintype.card J ≤ 4*r)
    (s : J → Prop) [DecidablePred s] (hs : ∃ u, s u) (hs' : ∃ u, ¬ s u) :
    Bound (bend s (act (fun u => matrix M.box (D.masked (t u)))
      (Tensor.joint (state ν.toMeasure) (scaled i j ν R M.box)))) (∏ u, D.price B c (t u)) := by
  let e := (Fintype.equivFin J).symm
  have : Nonempty J := ⟨hs.choose⟩
  have : Nonempty (Fin (Fintype.card J)) := ⟨e.symm hs.choose⟩
  have hh := D.finite_bound h hb hc hr (t ∘ e) hn (fun u => s (e u))
    ⟨e.symm hs.choose, by simpa using hs.choose_spec⟩
    ⟨e.symm hs'.choose, by simpa using hs'.choose_spec⟩
  rw [← e.prod_comp (fun u => D.price B c (t u))]
  refine bend_restrict e s (fun _ => id) (fun _ => Function.injective_id) ?_ hh
  exact act_relabel e (fun u => matrix M.box (D.masked (t u)))
    (joint_equiv (state ν.toMeasure) (scaled i j ν R M.box) e)

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
