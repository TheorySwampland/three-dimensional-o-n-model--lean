module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Bare
import Mathlib.Tactic.Ring

/-! A pair of disjoint bundles and at most one raw point per reserved label fit in the stable measuring budget. -/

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

theorem budget (hB : TreeJet.Layout.budget m N ≤ B₀) (hj : 25*width m ≤ j) :
    j*Entry.cost N j + j*Entry.cost N j + j ≤ j^B₀ := by
  have hw := width_pos m
  have hj' : 3 ≤ j := by omega
  have h₀ : 0 < j := by omega
  have hc : j ≤ j*Entry.cost N j := Nat.le_mul_of_pos_right _ (pow_pos h₀ _)
  have hb : (N*4+1)*3+2 ≤ B₀ := by unfold TreeJet.Layout.budget at hB; omega
  refine le_trans ?_ (Nat.pow_le_pow_right h₀ hb)
  rw [pow_succ,pow_succ]
  calc
    _ ≤ (j*Entry.cost N j + j*Entry.cost N j) + j*Entry.cost N j :=
      Nat.add_le_add le_rfl hc
    _ = (j^((N*4+1)*3)*j)*3 := by unfold Entry.cost; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hj'

variable [Nonempty A]

theorem faithful (hB : TreeJet.Layout.budget m N ≤ B₀) (hj : 25*width m ≤ j)
    (h : StableLaw K B₀ j k r δ η Q)
    (hp : Entry.Bundle K j (j*Entry.cost N j) W P)
    (ht : Entry.Bundle K j (j*Entry.cost N j) W' Z)
    (hd : Disjoint W W') (hz : Fintype.card α ≤ j) (z : α → ↥S) :
    Q.Faithful ((P.join (bare z)).join Z) k r δ η :=
  h (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hB; omega))
    (attach (hp.join ht hd).sensed z ((Nat.add_le_add le_rfl hz).trans (budget hB hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
