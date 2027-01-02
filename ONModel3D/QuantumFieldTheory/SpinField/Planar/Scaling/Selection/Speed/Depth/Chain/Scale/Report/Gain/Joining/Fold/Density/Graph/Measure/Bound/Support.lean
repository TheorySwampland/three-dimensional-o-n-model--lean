module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Length

/-! Keep track of the degree of each summand in the word algebra. Only products add degrees, whereas arbitrary linear combinations retain a common bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound

open Finset Network Network.Flow
open Flow.Mark (Book Space Leg token)
open WordJet (Direction)
open scoped Classical

variable {m n P : ℕ} {X Y : Space Direction} {O : Multiset Leg → Prop}

def Short (n : ℕ) (X : Space Direction) := Supported (fun w => w.card ≤ n) X

theorem Short.induction {A : Space Direction → Prop} (h : Short n X)
    (atoms : ∀ w : Multiset Leg, w.card ≤ n → A (w.map (token Direction)).prod)
    (zero : A 0) (add : ∀ x y, A x → A y → A (x+y))
    (smul : ∀ a : Direction, ∀ x, A x → A (a • x)) : A X := by
  unfold Short Supported at h
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨w,hw⟩,rfl⟩ := hu
    exact atoms w (hw.elim id (fun he => by rw [he]; simp))
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

theorem Short.promote (h : Short n X) (hO : ∀ w : Multiset Leg, w.card ≤ n → O w) :
    Supported O X :=
  h.induction (fun _ hw => supported (Or.inl (hO _ hw))) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) (fun a _ => Submodule.smul_mem _ a)

theorem Short.mixed (h : Short n X) (O : Multiset Leg → Prop) :
    Supported (Mixed O n) X :=
  h.promote fun w hw => ⟨0,w,Or.inr rfl,hw,(zero_add _).symm⟩

theorem Short.mono (h : Short n X) (hn : n ≤ m) : Short m X :=
  h.promote fun _ hw => hw.trans hn

theorem Short.single (z : Leg) : Short 1 (token Direction z) := by
  simpa [Short] using (supported (O := fun w => w.card ≤ 1) (w := {z}) (Or.inl (by simp)))

theorem Short.mul (h : Short m X) (g : Short n Y) : Short (m+n) (X*Y) := by
  refine h.induction (A := fun x => Short (m+n) (x*Y)) ?_ ?_ ?_ ?_
  · intro u hu
    refine g.induction (A := fun y => Short (m+n) ((u.map (token Direction)).prod*y)) ?_ ?_ ?_ ?_
    · intro v hv
      rw [← Multiset.prod_add,← Multiset.map_add]
      exact supported (Or.inl ((Multiset.card_add ..).trans_le (Nat.add_le_add hu hv)))
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    intro a x hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hx
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro x y hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  intro a x hx
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ hx

theorem product {ι : Type} {I : Finset ι} {f : ι → Space Direction} {d : ι → ℕ}
    (hf : ∀ i ∈ I, Short (d i) (f i)) :
    Short (∑ i ∈ I, d i) (∏ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact supported_one _
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Bound
end
