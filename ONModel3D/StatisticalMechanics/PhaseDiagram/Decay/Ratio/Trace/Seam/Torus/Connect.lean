module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus.Site
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Positive

/-! The lower half of a dyadic torus is connected: every site descends to the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus

open StatMech.FrontierA Relation

variable {L : ℕ} {k : Fin 3}

theorem bonded_symm {I E : Type} {u v : E → I} {x y : I} (h : Bonded u v x y) :
    Bonded u v y x := h.imp fun _ => Or.symm

def origin (L : ℕ) (k : Fin 3) : Periodic.Half L k :=
  ⟨0, by simp [isingTorusInLowerHalf]⟩

theorem descend (n : ℕ) : ∀ x : Periodic.Half L k, ∑ j, (x.1 j).val = n →
    ReflTransGen (Bonded (source (k := k)) target) x (origin L k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn
    by_cases hx : x.1 = 0
    · rw [show x = origin L k from Subtype.ext hx]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
      let y : Periodic.Half L k := ⟨x.1 - isingTorusStep j, lower_sub x.2 hj⟩
      have hy : ∑ i, (y.1 i).val < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · change ((x.1 - isingTorusStep j : DyadicTorus L) i).val ≤ _
          rw [sub_step_apply]
          split_ifs with h
          · rw [val_pred (h ▸ hj)]
            omega
          · exact le_rfl
        · change ((x.1 - isingTorusStep j : DyadicTorus L) j).val < _
          have := (ZMod.val_ne_zero (x.1 j)).mpr hj
          rw [sub_step_apply, ite_eq_left rfl, val_pred hj]
          omega
      refine ReflTransGen.head ?_ (ih _ hy y rfl)
      have he : x.1 - isingTorusStep j + isingTorusStep j = x.1 := sub_add_cancel _ _
      exact ⟨⟨(x.1 - isingTorusStep j, j), y.2, by rw [he]; exact x.2⟩,
        .inr ⟨rfl, Subtype.ext he⟩⟩

theorem connected (x y : Periodic.Half L k) :
    ReflTransGen (Bonded (source (k := k)) target) x y :=
  have : Std.Symm (Bonded (source (L := L) (k := k)) target) := ⟨fun _ _ => bonded_symm⟩
  (descend _ x rfl).trans (ReflTransGen.stdSymm.symm _ _ (descend _ y rfl))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Torus
end
