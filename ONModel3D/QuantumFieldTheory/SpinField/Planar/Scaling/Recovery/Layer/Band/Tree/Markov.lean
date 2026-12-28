module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Link

/-! The finite sampling identities along a chain imply the exact
joint kernel of the initial and terminal records. For a transition
it suffices to retain the initial box in addition to its inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory
open UniqueCFT.Report (Law)
open Letter (Word)

variable {E H A B : Type} [MeasurableSpace E] [Fintype A] [Fintype B]
    {μ : Measure E} {r m : ℕ}

/-- The initial record carries no additional information about a
new word conditional on its parent word. -/
def Follows (μ : Measure E) (a : E → Site → H) (x : E → Site → A) (z : E → Site → B)
    (T : Site → Word A m → Law B) : Prop :=
  ∀ D N (w : Word H D) (u : Word A (combine N m)) (v : Word B N),
    μ.real {e | word (combine N m) x e = u ∧ word D a e = w ∧ word N z e = v} =
      μ.real {e | word D a e = w ∧ word (combine N m) x e = u} * (transition T u).mass v

omit [Fintype A] in
theorem Follows.first {x : E → Site → A} {z : E → Site → B} {T : Site → Word A m → Law B}
    (h : Follows μ x x z T) : Linked μ x z T := by
  intro N w v
  simpa only [and_self_left,and_self] using h (combine N m) N w w v

variable [IsProbabilityMeasure μ] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Linked.next [Nonempty H] {a : E → Site → H} {x : E → Site → A} {z : E → Site → B}
    {K : Site → Word H r → Law A} {T : Site → Word A m → Law B}
    (h : Linked μ a x K) (hx : Measurable x) (ht : Follows μ a x z T) :
    Linked μ a z (merge K T) := by
  intro N w v
  let q (i : Site) := if hi : i ∈ box (combine N (combine m r)) then w ⟨i,hi⟩
    else Classical.choice (inferInstance : Nonempty H)
  have hq : (box (combine N (combine m r))).restrict q = w := by
    funext i
    exact dite_eq_left i.property
  rw [← hq,transition_merge,← combine_assoc,split_event (word_measurable (combine N m) hx),
    Law.bind_mass,Law.mean,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Set.mem_ofPred_eq]
  rw [ht,h,mul_assoc]

theorem chain [Nonempty A] (K : Site → Word A r → Law A) {x : ℕ → E → Site → A}
    (hm : ∀ i, Measurable (x i)) (h : ∀ i, Follows μ (x 0) (x i) (x (i+1)) K)
    (t : ℕ) : Linked μ (x 0) (x (t+1)) (power K t) := by
  induction t with
  | zero => exact (h 0).first
  | succ t ih => exact ih.next (hm _) (h _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
