module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer

/-! An approximation error in the finite weighted sample can
be assigned to the unique empty history. This leaves all
nonempty contributions and every mesh budget unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Shield.Frontier.Letter
open scoped Classical

variable {X : Type} {R : Register X} {B c E x z : ℝ} {L n j : ℕ} {v : ℕ → ℝ}

theorem Layer.shift (h : Layer B L n v j R x z) (hc : |c| ≤ E) :
    Layer (B+E) L n v j R (x+c) (z+c) := by
  have he : 0 ≤ E := (abs_nonneg _).trans hc
  induction h generalizing c with
  | done hx => exact .done ((abs_add_le _ _).trans (add_le_add hx hc))
  | @step j R G I S U w m x f g T hj hL hw hm hb hx past added _ ih =>
    let e : Finset I → ℝ := fun V => if V = ∅ then c else 0
    let f' := fun V => f V + e V
    let g' := fun V => g V + e V
    have hg : g ∅ + c = g' ∅ := by simp [g',e]
    rw [hg]
    refine .step (f := f') (g := g') hj hL hw hm hb ?_ past added ?_
    · have ha : Attached (G.neighbors S U) (G.hits S U (R.current j)) ∅ := by
        intro A hA hne
        exact (hne.ne_empty (subset_empty.mp hA)).elim
      simp only [f',mul_add,sum_add_distrib,← hx]
      refine congrArg (x + ·) ?_
      rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),ha⟩)]
      · simp [e]
      intro V _ hV
      rw [show e V = 0 from ite_eq_right hV,mul_zero]
    · intro V hV hA
      refine ih V hV hA ?_
      unfold e
      split
      · exact hc
      · exact abs_zero.trans_le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
