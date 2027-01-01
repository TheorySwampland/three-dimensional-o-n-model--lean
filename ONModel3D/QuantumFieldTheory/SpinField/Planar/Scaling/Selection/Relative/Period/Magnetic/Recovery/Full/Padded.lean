module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart

/-! Vacuum children in a larger row leave all exterior tests unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Pad

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet)
open Slot (Mass point)
open Initial.Place (act Valid Invariant blank stack_mem)
open Mark.Tree (nodes nodes_join mem_nodes)
open Initial (Separate Tested)
open Placement (Layout)
open Local (multiply)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {n k t : ℕ} {η : Wide}
    {P : Probes n F u} {R : Family → Jet ℂ n}

theorem same_nodes (hr : Invariant F R) {v w : Family} (hv : Valid F v) (hw : Valid F w)
    (h : nodes v = nodes w) : R v = R w := by
  have he : act Network.Flow.Frame.unit = id := by
    funext a
    rw [act,Network.Flow.Frame.unit,scale_one]
    cases a <;> simp [Placement.shift]
  apply hr Network.Flow.Frame.unit v w hv hw
  rw [he,image_id,h]

variable {p : Fin t → Fin k} (h : Function.Injective p)
    (L : Layout F q u k) (T : Layout F q u t)
    (hc : ∀ i, L.center (p i) = T.center i)
    (hs : ∀ i, L.scale (p i) = T.scale i)
    (hA : 1 ≤ F.protect) (hq : q < 1/2)

include h hc hs in
theorem pad_nodes (x : Fin t → Slot.Local F q) :
    nodes (L.assemble (Function.extend p x (fun _ => blank F q))).val =
      nodes (T.assemble x).val := by
  ext a
  rw [Layout.assemble,Layout.assemble,stack_mem,stack_mem]
  have he (i) :
      L.families (Function.extend p x (fun _ => blank F q)) (p i) = T.families x i := by
    rw [Layout.families,Layout.families,h.extend_apply,hc,hs]
  constructor
  · rintro ⟨j,hj⟩
    by_cases hi : ∃ i, p i = j
    · obtain ⟨i,rfl⟩ := hi
      exact ⟨i,by rwa [he] at hj⟩
    rw [Layout.families,Function.extend_apply' _ _ _ hi,mem_nodes] at hj
    obtain ⟨i,_⟩ := hj
    exact Fin.elim0 i
  exact fun ⟨i,hi⟩ => ⟨p i,by rwa [he]⟩

include h in
theorem padded_separate {f : (Fin k → Mass F q) → ℝ} (hf : Separate f) (M : Mass F q) :
    Separate (fun x => f (Function.extend p x (fun _ => M))) := by
  intro x i
  have he (a : Mass F q) :
      Function.extend p (Function.update x i a) (fun _ => M) =
        Function.update (Function.extend p x (fun _ => M)) (p i) a := by
    funext j
    by_cases hj : ∃ l, p l = j
    · obtain ⟨l,rfl⟩ := hj
      rw [h.extend_apply]
      by_cases hi : l = i
      · subst l; simp
      rw [Function.update_of_ne hi,Function.update_of_ne (h.ne hi),h.extend_apply]
    rw [Function.extend_apply' _ _ _ hj,
      Function.update_of_ne (show j ≠ p i from fun e => hj ⟨i,e.symm⟩),
      Function.extend_apply' _ _ _ hj]
  simp_rw [he]
  exact hf _ _

variable (g : Chart η P R) (hr : Invariant F R) {O : Family} (ho : Exterior F u O)

include g hA hq in
theorem separate_read (O : Family) (l : Module.Dual ℝ (Jet ℂ n)) :
    Separate (fun x => l (testAt (P O) (L.product η hA hq x))) := by
  intro x i
  obtain ⟨a,ha,he⟩ := rows g O L hA hq x i l
  obtain ⟨B,hB⟩ := (show Tested a from ha)
  exact ⟨B,fun m => (he m).trans (hB _)⟩

include h hc hs g hr ho in
theorem padded (U : Fin t → Values n (Mass F q)) :
    pair (P O) (multiply n (L.product η hA hq)
      (Function.extend p U (fun _ => Power.pure 1 (point η (blank F q))))) =
    pair (P O) (multiply n (T.product η hA hq) U) := by
  refine pad h _ _ _ _ _ fun w => ?_
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro l
  rw [map_sub,sub_eq_zero]
  refine Seed.separate_eq η (padded_separate h (separate_read L hA hq g O l) _)
    (separate_read T hA hq g O l) (fun x => ?_) w
  have he : Function.extend p (point η ∘ x) (fun _ => point η (blank F q)) =
      fun j => point η (Function.extend p x (fun _ => blank F q) j) := by
    funext j
    by_cases hj : ∃ i, p i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [h.extend_apply,h.extend_apply]
      rfl
    rw [Function.extend_apply' _ _ _ hj,Function.extend_apply' _ _ _ hj]
  rw [he,L.product_point,Function.comp_def,T.product_point,g.point_eq,g.point_eq]
  refine congrArg l (same_nodes hr (ho.join hA _) (ho.join hA _) ?_)
  rw [nodes_join,nodes_join,pad_nodes h L T hc hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Pad
end
