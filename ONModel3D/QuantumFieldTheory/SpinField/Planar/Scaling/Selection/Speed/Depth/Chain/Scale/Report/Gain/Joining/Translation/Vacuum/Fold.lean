module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Group

/-! Project all connected components to parent supports and sum equal-support activities exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I J A : Type*} [CommSemiring A] {G : Gas I} {H : Gas J}
    {S : Finset I} {π : I → J}

theorem Projects.fold_over (h : Projects G H S π) (V : I → A) (T : Finset J) :
    G.partition V (over S π T) = H.partition (fold S π V) T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    induction T using Finset.induction_on with
    | empty => simp [over,Gas.empty]
    | @insert y T hy _ =>
      have he : over S π (insert y T) = fiber S π y ∪ over S π T := by
        ext
        simp only [over,fiber,mem_filter,mem_insert,mem_union]
        tauto
      have ht : T ⊂ insert y T := ssubset_insert hy
      have hv : H.avoid T {y} ⊂ insert y T := (H.avoid_subset T _).trans_ssubset ht
      rw [he,h.insert_fiber V hy Subset.rfl,H.insert_eq _ hy,ih T ht,ih _ hv]
      rfl

theorem Projects.fold_eq (h : Projects G H S π) (V : I → A) {T : Finset J}
    (ht : ∀ i ∈ S, π i ∈ T) : G.partition V S = H.partition (fold S π V) T := by
  have he := h.fold_over V T
  rwa [show over S π T = S from filter_true_of_mem ht] at he

variable {E X : Type*} [CommRing E] [Algebra ℂ E] {G' : Gas (Atom I)}
    {rank : I → ℕ} {a : I → ℂ} {U : I → Finset X} {N : X → Finset X} {m : I → ℕ}
    {B : ℝ} {T : Finset J} {label : Finset (Atom I) → J}

theorem Local.fold (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    (ht : Tracks G G') (hp : Projects (blocks G') H (next G' G S) label)
    (hl : ∀ i ∈ next G' G S, label i ∈ T) (V : I → E) :
    G.partition V S = Complex.exp (value G rank a S) •
      H.partition (Vacuum.fold (next G' G S) label (activity G rank S a V)) T := by
  rw [h.transfer hr ht,hp.fold_eq _ hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
