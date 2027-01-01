module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Coordinate

/-! Insert one hidden letter in the predicted sample, using the very conditional distribution estimated on the complete masked record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Finset Reference
open Trace (Local shown symbol conditional)
open Radial.Magnetic.Word.Random (Kernel)
open UniqueCFT.Report (Law)
open Carrier.Balance (batch tape weave)
open scoped Classical

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {V I O W : Finset Site} {i : Site} {E : ℝ}

variable {p : Law (Trace.Pattern F V)} {K : F → Law C} {R : Kernel (Trace.Pattern C V) (Trace.Pattern F V)}

theorem insert_site (hR : Accurate p K R I O E) (hi : i ∈ V) (he : Disjoint W O)
    {δ : ℝ}
    (cost : Trace.cost univ (tape p K).mass (shown (I ∪ O)) (symbol i) (Trace.nearby W) ≤ δ) :
    Accurate p K (extend R (draw (tape p K) i (I ∪ O) W) (write i)) (insert i I) O (δ+E) := by
  intro G hG
  have h₁ := projected p K hG hi cost
  have h₂ := hR _ (revised_bound (tape p K) he hG)
  have eq : replace p K R (revised (tape p K) i I O W G) =
      replace p K (extend R (draw (tape p K) i (I ∪ O) W) (write i)) G := by
    unfold replace
    refine congrArg p.mean (funext fun x => congrArg (batch K x).mean (funext fun y => ?_))
    exact (apply_extend R _ _ y (fun z => G z x y)).symm
  rw [eq] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem adjacent (p : Law (Trace.Pattern F V)) (K : F → Law C) (n : ℕ)
    (hf : ∀ (M : Finset Site) (j : Site), M ⊆ V → j ∉ M → Trace.window n j ⊆ V →
      Trace.cost univ (tape p K).mass (shown M) (symbol j) (Trace.nearby (Trace.window n j)) ≤ E)
    (hi : Trace.Buffered I W n) (hw : W ⊆ V) (ho : O ⊆ V) (he : Disjoint W O) :
    ∃ R : Kernel (Trace.Pattern C V) (Trace.Pattern F V),
      Local W R.mass ∧ Accurate p K R I O (I.card*E) := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨point (Classical.arbitrary _),fun _ _ _ => rfl,?_⟩
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact empty p K _ O
  | @insert i I hne ih =>
    have hj : Trace.Buffered I W n := fun j hj => hi j (mem_insert_of_mem hj)
    have hu := hi i (mem_insert_self ..)
    have hW : i ∈ W := hu (Trace.window_self n i)
    have hv := hu.trans hw
    have hd : Disjoint (Trace.window n i) O := he.mono_left hu
    have he' : i ∉ I ∪ O := by
      intro h
      exact (mem_union.mp h).elim hne (disjoint_left.mp he hW)
    obtain ⟨R,hR,hA⟩ := ih hj
    have hc := hf _ i (union_subset (hj.subset.trans hw) ho) he' hv
    have ha := insert_site hA (hw hW) hd hc
    rw [card_insert_of_notMem hne,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact ⟨_,extended (tape p K) R hR hu hd,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
