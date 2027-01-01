module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm

/-! The first arm is the identity. Every later arm adds just one
chain outside the old family, leaving each old native chart intact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

def prepend {E : Type} (a : E) (v : Fin n → E) : Fin (n+1) → E :=
  Fin.cons (α := fun _ => E) a v

theorem cons_zero {E : Type} (a : E) (v : Fin n → E) :
    prepend a v 0 = a := Fin.cons_zero (α := fun _ => E) a v

theorem cons_succ {E : Type} (a : E) (v : Fin n → E) (j : Fin n) :
    prepend a v j.succ = v j := Fin.cons_succ (α := fun _ => E) a v j

def shell (c : Point 2) (a : Spacing) (n : ℕ) : Item := .inr (c,a,n)

abbrev grow (w : Space) (hw : Anchor w) (a : Spacing) : ℕ → Graph → Graph
  | 0, g => g
  | n+1, g =>
    ⟨⟨g.word.1+1,prepend (shell hw.center a n) g.word.2⟩,prepend hw.pole g.pole,
      by
        intro i
        cases i using Fin.cases with
        | zero => simpa only [cons_zero] using hw.norm
        | succ i => simpa only [cons_succ] using g.unit i⟩

variable (w) (hw : Anchor w) (a) (n) (g)

theorem grow_length : (grow w hw a n g).word.1 ≤ g.word.1+1 := by
  cases n with
  | zero => exact Nat.le_succ _
  | succ n => exact le_rfl

theorem grow_count : count (grow w hw a n g).word.2 = n + count g.word.2 := by
  cases n with
  | zero => rw [zero_add]
  | succ n =>
    change (∑ i : Fin (g.word.1+1), (prepend (shell hw.center a n) g.word.2 i).marks) = _
    rw [Fin.sum_univ_succ]
    simp only [cons_zero,cons_succ]
    rfl

theorem measurable_grow : Measurable (grow w hw a n) := by
  cases n with
  | zero => exact measurable_id
  | succ n =>
    apply Graph.measurable
    intro m
    let x (u : Graph.Input m) := prepend (shell hw.center a n) u.1
    let z (u : Graph.Input m) : Graph.Poles (m+1) :=
      ⟨prepend hw.pole u.2.val,(grow w hw a (n+1) (Graph.assemble m u)).unit⟩
    refine (Graph.measurable_assemble (m+1)).comp
      ((show Measurable x from ?_).prodMk (show Measurable z from ?_))
    · refine measurable_pi_iff.mpr fun i => ?_
      cases i using Fin.cases with
      | zero => simp only [x,cons_zero]; exact measurable_const
      | succ i =>
        simp only [x,cons_succ]
        exact (measurable_pi_apply i).comp measurable_fst
    refine Measurable.subtype_mk (measurable_pi_iff.mpr fun i => ?_)
    cases i using Fin.cases with
    | zero => simp only [cons_zero]; exact measurable_const
    | succ i =>
      simp only [cons_succ]
      exact (measurable_pi_apply i).comp (measurable_subtypeVal.comp measurable_snd)

theorem tuned (h : ∃ j : ℤ, a.val = F.period^j) (hg : F.Tuned g.word) :
    F.Tuned (grow w hw a n g).word := by
  cases n with
  | zero => exact hg
  | succ n =>
    intro i
    change Fin (g.word.1+1) at i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨_,he⟩ := h
      exact Slot.tuned_of_power F he
    | succ i => simpa only [grow,cons_succ] using hg i

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
