module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! After both cuts the two exterior jump factors do not depend
on the middle. The two exterior holding-time integrals can be
performed first by commutation of absolute time primitives. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal

variable {I E : Type} [DecidableEq I] [Fintype E] {D : I → Prop}
  {a b x : I} {p q : Prefix D} {w : List I} (g : Bridge.Graph I E)

@[expose] noncomputable def edge (a : I) (p : Prefix D) : ℝ≥0∞ :=
  bare g p.val.2 a (p.val.2 :: p.val.1.reverse)

private theorem start_of_bare (h : bare g a b w ≠ 0) : Starts a w := by
  cases w with
  | nil => exact (h rfl).elim
  | cons i v =>
    rw [bare] at h
    split at h
    · rename_i he
      exact ⟨v,by rw [he.1]⟩
    contradiction

theorem middle_of_bare (p q : Prefix D) (h : bare g p.val.2 q.val.2 w ≠ 0) :
    Middle p q w :=
  ⟨start_of_bare g h,start_of_bare (b := p.val.2) g (by rwa [Site.bare_reverse])⟩

private theorem bare_front (a b : I) (p : Prefix D) (h : Starts p.val.2 w) :
    bare g a b (p.val.1 ++ w) = edge g a p * bare g p.val.2 b w := by
  obtain ⟨v,rfl⟩ := h
  exact Signed.bare_cut g _ _

theorem bare_splice (a b : I) (h : Middle p q w) :
    bare g a b (splice p q w) =
      (edge g a p * edge g b q) * bare g p.val.2 q.val.2 w := by
  have hs : Starts p.val.2 (w ++ q.val.1.reverse) := by
    obtain ⟨v,rfl⟩ := h.1
    exact ⟨_,List.cons_append ..⟩
  rw [splice,List.append_assoc,bare_front g a b p hs,
    ← Site.bare_reverse g b p.val.2,List.reverse_append,List.reverse_reverse,
    bare_front g b p.val.2 q h.2,Site.bare_reverse,mul_assoc]

theorem integrate_splice {F : Reading I} (hf : Measurable F) (p q : Prefix D) (w : List I) :
    integrate (splice p q w) F = integrate (p.val.1 ++ q.val.1) (integrate w F) := by
  rw [splice,Signed.integrate_append,Signed.integrate_append,Signed.integrate_append,
    Signed.integrate_reverse q.val.1 hf,integrate_comm w q.val.1 hf]

/-- All radii in the interior remain pristine until the middle starts. -/
theorem integrate_prefix {F H : Reading I} (u : List I) (hu : ∀ i ∈ u, ¬ D i)
    (h : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → (∀ i, D i → r i = 1) → F r ≤ H r) :
    integrate u F 1 ≤ integrate u H 1 := by
  suffices he : ∀ r : I → ℝ, 0 ≤ r → r ≤ 1 → (∀ i, D i → r i = 1) →
      integrate u F r ≤ integrate u H r from he 1 zero_le_one le_rfl (fun _ _ => rfl)
  induction u with
  | nil => exact h
  | cons i u ih =>
    intro r hr hR he
    rw [integrate,integrate,primitive,primitive]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht =>
      ih (List.forall_mem_cons.mp hu).2 _
        (record_nonneg (a := i) (h := initial r) hr ht.1.le)
        ((record_le (a := i) (h := initial r) ht.2.le).trans hR) ?_
    intro y hy
    rw [Function.update_of_ne (show y ≠ i from fun hg =>
      hu _ List.mem_cons_self (hg ▸ hy))]
    exact he y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
