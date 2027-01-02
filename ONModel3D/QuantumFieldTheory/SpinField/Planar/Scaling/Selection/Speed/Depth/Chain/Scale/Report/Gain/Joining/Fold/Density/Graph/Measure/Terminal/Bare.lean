module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage
import Mathlib.Tactic.Ring

/-! Reserve the finitely many raw point observations as one deterministic readout. A permutation of the outputs keeps the same joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
variable {α C : Type} [Fintype α] [Fintype C] {z : α → ↥S} {f : α → A → Direction}
    {m N B₀ j n b b' : ℕ} {K : Channel (width m) A}
    {Z : Kernel (↥S → A) C} {W' : Set Site}

def bare (z : α → ↥S) : Kernel (↥S → A) (α → A) :=
  Kernel.reveal (fun x i => x (z i))

def values (f : α → A → Direction) (y : α → A) : Direction :=
  ∏ i, f i (y i)

def both (a : E → Direction) (f : α → A → Direction) (y : E × (α → A)) :=
  a y.1 * values f y.2

theorem value (z : α → ↥S) (a : E → Direction) (f : α → A → Direction)
    (P : Kernel (↥S → A) E) :
    report (P.join (bare z)) (both a f) =
      report P a * ∏ i, (fun x : ↥S → A => f i (x (z i))) := by
  rw [← show report P a * report (bare z) (values f) =
    report (P.join (bare z)) (both a f) from report_mul ..]
  rw [bare,Kernel.report_reveal]
  funext x
  rw [Pi.mul_apply,Pi.mul_apply,Finset.prod_apply]
  rfl

theorem localize (hp : Located P W) (hz : ∀ i, (z i).val ∈ W) :
    Located (P.join (bare z)) W := by
  intro x y h
  have he : (fun i => x (z i)) = fun i => y (z i) := funext fun i => h _ (hz i)
  funext a
  by_cases ha : (fun i => y (z i)) = a.2
  · simp only [Kernel.join,hp _ _ h,bare,Kernel.reveal,he,ite_eq_left ha]
  simp only [Kernel.join,hp _ _ h,bare,Kernel.reveal,he,ite_eq_right ha]

theorem attach (h : Survey.Sensed K b j (P.join Z).prob)
    (z : α → ↥S) (hb : b + Fintype.card α ≤ b') :
    Survey.Sensed K b' j ((P.join (bare z)).join Z).prob := by
  let R := univ.image (fun i => (z i).val)
  have hr : R ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (z i).property
  let v := fun i => (⟨(z i).val,mem_image_of_mem _ (mem_univ i)⟩ : ↥R)
  have hc : R.card ≤ Fintype.card α := card_image_le.trans_eq card_univ
  have hs := h.attach hr (bare v).privateLaw ((Nat.add_le_add_left hc b).trans hb)
  let e : (E × (α → A)) × C ≃ (E × C) × (α → A) :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun y => ((y.1.1,y.2),y.1.2),fun _ => rfl,fun _ => rfl⟩
  have he : ((P.join (bare z)).join Z).prob = fun x y =>
      (P.join Z).prob x (e y).1 * (bare v).prob (Meet.Reading.project hr x) (e y).2 := by
    funext x y
    exact mul_right_comm (P.prob x y.1.1) ((bare z).prob x y.1.2) (Z.prob x y.2)
  rw [he]
  exact Entry.relabel hs e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
