module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template

/-! Agreement on the interior span determines the ordinary pairing of all templates, without any inverse in the hypotheses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound)
open QFTInfra.Foundation (radius)

variable {κ : Type} [Fintype κ] {F : Frame κ} {K : Kernel 2} {Δ : ℝ} {k : Kit κ}
    {L : Space ℝ →ₗ[ℝ] ℝ} {w : Family}

omit [Fintype κ] in
theorem plain_interior (h : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hp : Plain w) : Interior w := by
  have hz (i : Fin w.1) : (w.2 i).hole F.protect = 0 := by
    have hi := hp i
    cases he : w.2 i with
    | inl x => rfl
    | inr x => rw [he] at hi; exact (Nat.succ_ne_zero _ hi).elim
  refine ⟨hp,fun i j he => ?_⟩
  dsimp only at he
  by_contra hi
  have hh : Free F.protect F.ratio.val (w.2 i) (w.2 j) := hw hi
  have hm (i : Fin w.1) := mul_pos h.pos ((w.2 i).last_pos F.ratio_ge)
  rcases hh with hh|hh|hh
  · rw [Apart,he,sub_self,Mobius.Table.radius_zero] at hh
    exact hh.not_ge (add_pos (hm i) (hm j)).le
  · rw [Within,hz] at hh
    exact hh.not_ge (add_nonneg (Mobius.radius_nonneg _) (hm i).le)
  rw [Within,hz] at hh
  exact hh.not_ge (add_nonneg (Mobius.radius_nonneg _) (hm j).le)

theorem Agrees.reference_plain (h : Agrees L K Δ) (ha : Fit F)
    (hs : Sound K Δ k F.protect F.ratio.val) (hw : Legal F.protect F.ratio.val w.2)
    (hp : Plain w) :
    moment L w = reference K Δ k F.protect F.ratio.val w := by
  have hi : word ℝ w ∈ inside ℝ := Submodule.subset_span ⟨w,plain_interior ha hw hp,rfl⟩
  rw [moment,h _ hi,reference_eq hw,hp.plot hs hw,encode_word,allLegs]
  exact congrArg (Mobius.Table.value K) (Finset.prod_congr rfl fun i _ => (ite_eq_left (hp i)).symm)

theorem Agrees.initial (h : Agrees L K Δ) (ha : Fit F)
    (hs : Sound K Δ k F.protect F.ratio.val) (i j : Fin F.ends.count) :
    view L (F.topWord i Frame.unit.2) (word ℝ (F.lowWord j)) =
      Mobius.Table.value K ((F.ends.outer i).product Δ F.ends.unit *
        (F.ends.inner j).product Δ F.ends.unit) := by
  rw [view_word,h.reference_plain ha hs (ha.pair i j)
    ((F.topWord_plain i Frame.unit.2).join (F.lowWord_plain j))]
  exact ha.bridge_zero hs i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
