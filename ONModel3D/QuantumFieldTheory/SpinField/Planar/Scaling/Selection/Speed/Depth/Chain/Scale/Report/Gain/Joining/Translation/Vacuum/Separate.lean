module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Adjustment

/-! The ordered logarithm splits over separated objects, even when their insertion ranks interleave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {a : I → ℂ} {w : I → ℝ} {rank : I → ℕ}
    {s t : Finset I}

theorem separate (h : G.Small a w (s ∪ t)) (hr : Set.InjOn rank ↑(s ∪ t))
    (hd : G.Apart s t) : value G rank a (s ∪ t) = value G rank a s + value G rank a t := by
  induction s using Finset.induction_on with
  | empty => simp [value]
  | @insert i s hi ih =>
    have ha : G.Apart s t := hd.restrict (subset_insert _ _) Subset.rfl
    have hb : s ∪ t ⊆ insert i s ∪ t := union_subset_union (subset_insert ..) Subset.rfl
    have he : i ∉ s ∪ t :=
      notMem_union.mpr ⟨hi,disjoint_left.mp hd.disjoint (mem_insert_self ..)⟩
    have hh := ih (h.restrict hb) (hr.mono (coe_subset.mpr hb)) ha
    have h₁ := hr.mono (coe_subset.mpr (show insert i s ⊆ insert i s ∪ t from subset_union_left))
    have h₂ := h.restrict (show insert i s ⊆ insert i s ∪ t from subset_union_left)
    have ht := (h.restrict subset_union_right).nonzero
    rw [insert_union] at h hr ⊢
    rw [Mayer.insertion he hr h,hh,Mayer.insertion hi h₁ h₂,← insert_union,
      hd.factor,ha.factor,mul_div_mul_right _ _ ht,add_assoc]

theorem connected (h : G.Small a w s) (hr : Set.InjOn rank ↑s) {b : Finset I}
    (ht : t ∈ G.removedSets s b) (he : 1 + correction G rank a t ≠ 1) : G.Connected t := by
  obtain ⟨hs,i,hi,_⟩ := G.affects.mp ht
  refine ⟨⟨i,hi⟩,fun u v hu hv hd ha => ?_⟩
  subst t
  have hz : difference (value G rank a) (u ∪ v) = 0 := by
    refine difference.separate _ hu hv ha.disjoint fun f hf => ?_
    have he' : (f ∩ u) ∪ (f ∩ v) = f := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr hf]
    have hl := (he'.le.trans hf).trans hs
    have ht := separate (h.restrict hl) (hr.mono (coe_subset.mpr hl))
      (ha.restrict inter_subset_right inter_subset_right)
    rwa [he'] at ht
  exact he (by rw [correction,hz,neg_zero,Complex.exp_zero,sub_self,add_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
