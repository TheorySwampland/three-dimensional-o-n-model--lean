module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Bin

/-! Split at vacant bins. Each leaf consists of two vacant stretches
around a single batch. Its middle stretch has at most the cardinality
of the batch plus the fixed terminal margin in long periods. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset

variable {I : Type} {s : Finset I} {f : I → ℕ} {a b c M N : ℕ}

inductive Divide (f : I → ℕ) (M N : ℕ) : ℕ → ℕ → Finset I → Prop where
  | batch {a l u c : ℕ} {s : Finset I} (nonempty : s.Nonempty)
      (left : Span f M N a l ∅) (middle : Span f M N l u s) (right : Span f M N u c ∅)
      (steps : u ≤ l + s.card + (N-M) + 1) : Divide f M N a c s
  | split {a b c : ℕ} {s t z : Finset I}
      (union : ∀ i, i ∈ z ↔ i ∈ s ∨ i ∈ t) (disjoint : Disjoint s t)
      (left : Divide f M N a b s) (right : Divide f M N b c t) : Divide f M N a c z

theorem Divide.nonempty (h : Divide f M N a c s) : s.Nonempty := by
  induction h with
  | batch h => exact h
  | split he _ _ _ ih _ =>
    obtain ⟨i,hi⟩ := ih
    exact ⟨i,(he i).mpr (.inl hi)⟩

theorem Divide.make (hmn : M ≤ N) (hf : ∀ i ∈ s, f i ≤ M) (hs : s.Nonempty)
    (h : Span f M N a c s) : Divide f M N a c s := by
  classical
  induction s using Finset.strongInductionOn generalizing a c with
  | _ s ih =>
    obtain ⟨i,hi,hlo⟩ := exists_min_image s f hs
    obtain ⟨j,hj,hhi⟩ := exists_max_image s f hs
    have ha := h.lower _ hi
    have hc := h.upper _ hj
    have hm := hf _ hj
    have hij := hlo _ hj
    rcases vacant_or_short f s i j hi hj hij with hd|⟨b,h₁,h₂,hv⟩
    · let u := if f j + 2 ≤ M then f j + 2 else N
      have hu : u ≤ M ∨ u = N := by unfold u; split <;> omega
      refine Divide.batch (l := f i) (u := u) hs
        ⟨h.start,.inl (hf i hi),ha,by simp,by simp⟩
        ⟨.inl (hf i hi),hu,?_,hlo,?_⟩
        ⟨hu,h.stop,?_,by simp,by simp⟩ ?_
      · unfold u; split <;> omega
      · intro l hl
        have := hhi l hl
        unfold u; split <;> omega
      · have := h.stop
        unfold u; split <;> omega
      · unfold u; split <;> omega
    let S := s.filter fun x => f x < b
    let T := s.filter fun x => b ≤ f x
    have hi' : i ∈ S := mem_filter.mpr ⟨hi,by omega⟩
    have hj' : j ∈ T := mem_filter.mpr ⟨hj,h₂⟩
    have hd : Disjoint S T := disjoint_left.mpr fun _ hx hy =>
      not_lt_of_ge (mem_filter.mp hy).2 (mem_filter.mp hx).2
    have hS : S ⊂ s := ⟨filter_subset _ _,fun e => disjoint_left.mp hd (e hj) hj'⟩
    have hT : T ⊂ s := ⟨filter_subset _ _,fun e => disjoint_left.mp hd hi' (e hi)⟩
    obtain ⟨hu,hw⟩ := h.cut (b := b) (by omega) (by omega) (by omega) hv
    refine Divide.split ?_ hd
      (ih S hS (fun l hl => hf l (hS.1 hl)) ⟨i,hi'⟩ hu)
      (ih T hT (fun l hl => hf l (hT.1 hl)) ⟨j,hj'⟩ hw)
    intro x
    simp only [S,T,mem_filter]
    exact ⟨fun hx => (lt_or_ge (f x) b).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩),
      fun h => h.elim And.left And.left⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
