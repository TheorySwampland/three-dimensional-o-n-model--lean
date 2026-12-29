module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask

/-! The central child is absent from the actual support. Padding by
an arbitrary letter only restores the indexing expected by the tree
representation, and has no effect on the rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit

open Reference MeasureTheory Filter Critical NonGaussian Stress
open Recovery.Letter Recovery.Layer.Band Recovery.Layer.Match
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "MaskUpdate" => Recovery.Letter.Restart.Mask.update

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] {q r : ℕ}
    {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {freq z t : ℝ} {g : J → RealTest} {m : ℕ}

def pad {B : Type} (a : B) (w : ↥((box m).erase 0) → B) (x : ↥(box m)) :=
  if h : x.val = 0 then a else w ⟨x.val,Finset.mem_erase.mpr ⟨h,x.property⟩⟩

def channel (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (freq : ℝ)
    (g : J → RealTest) (m : ℕ) (z t : ℝ) : Channel (width m) (A × Tag.Bits) where
  cell := (box m).erase 0
  rule w := MaskUpdate ψ f R e freq g m z t 0
    (pad (Classical.choice (Tag.channel e R freq 0).nonempty) w)

theorem omitted : (0 : Site) ∉ (channel ψ f R e freq g m z t).cell := Finset.notMem_erase _ _

theorem interior : Mixing.Interior (channel ψ f R e freq g m z t) := by
  intro i hi
  exact Tagged.interior (ψ := ψ) (f := f) (R := R) (e := e) (freq := freq)
    (g := g) (m := m) (z := z) (t := t) i (Finset.mem_of_mem_erase hi)

theorem rule :
    Terminal.rule (interior (ψ := ψ) (f := f) (R := R) (e := e) (freq := freq)
      (g := g) (m := m) (z := z) (t := t)) = MaskUpdate ψ f R e freq g m z t := by
  funext i w
  apply Recovery.Letter.Restart.Mask.independent ψ f R e freq g m z t 0
  intro x hx
  simp only [pad,dite_eq_right hx]
  rfl

omit [Fintype J] in
theorem uniform (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (freq : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest)
      (m : ℕ) (z t : ℝ) w a,
      κ ≤ ((channel ψ f R e freq g m z t).rule w).mass a := by
  obtain ⟨κ,hκ,h⟩ := Tag.channel_lower e R freq
  exact ⟨κ,hκ,fun _ _ _ _ _ a => h _ a⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged.Omit
end
