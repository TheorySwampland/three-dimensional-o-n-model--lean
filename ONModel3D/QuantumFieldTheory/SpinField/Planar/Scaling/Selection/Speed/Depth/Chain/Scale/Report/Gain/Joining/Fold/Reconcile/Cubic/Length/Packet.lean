module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Length.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Count

/-! Each erasure replaces its open side by at most one template. Repeating it
along a concentric chain does not increase the largest ordinary word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length

open Finset Cut Network.Diagram
open scoped Classical

variable {s : Shape} {α β κ : Type} [Fintype κ] {P : Program α β}
    {L n : ℕ} {H : ℝ}

theorem erase {W : Wall α β κ} (hw : W.Bounded L H) (hn : L ≤ n)
    (h : Span P n (L+n)) : Span (W.erase P) n (L+n) := by
  refine h.sub (Span.combine _ (fun ij => ?_))
  have h₀ := (Span.budget (hw.outside ij.2)).mono le_rfl (Nat.le_add_right L n)
  have h₁ := (Span.budget (hw.inside ij.1)).mono le_rfl (Nat.le_add_right L n)
  exact (h₁.mul ((Span.gate _).mul ((h₀.mul h).close le_rfl))).mono (by omega) le_rfl

theorem packet {W : ℕ → Wall α β κ} (d : ℕ) (hw : ∀ j < d, (W j).Bounded L H)
    (hn : L ≤ n) (h : Span P n (L+n)) : Span (Cut.Wall.packet W P d) n (L+n) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    exact erase (hw d (Nat.lt_succ_self _)) hn (ih (fun j hj => hw j (Nat.lt_succ_of_lt hj)))

theorem merge {D : Finset (Branch s)} {p : Branch s → Program α β} {m : Branch s → ℕ}
    (h : ∀ i ∈ D, Span (p i) (m i) (L + m i)) :
    Span (Scheme.merge D p) (∑ i ∈ D, m i) (L + ∑ i ∈ D, m i) := by
  constructor
  · intro x
    change (∑ i : D, (p i.val).free (x i)).card ≤ _
    rw [Multiset.card_sum,← D.sum_attach m]
    exact sum_le_sum fun i _ => (h i.val i.property).free (x i)
  intro x w hw
  change Sum.inl w ∈ ∑ i : D, (p i.val).done (x i) at hw
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hw
  exact ((h i.val i.property).closed (x i) w hi).trans (Nat.add_le_add_left
    (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) i.property) L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic.Length
end
