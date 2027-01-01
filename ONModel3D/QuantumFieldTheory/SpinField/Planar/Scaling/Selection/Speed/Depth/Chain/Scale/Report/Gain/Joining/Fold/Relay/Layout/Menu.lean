module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Menu

/-! Both menus use the actual coefficients of the measured book and
the same individual leg reports. The outside template carries its
inverted-word scale, and the inside template uses the direct weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)
open QFTInfra.Foundation (Point)
open scoped Classical

abbrev Readout (A D : Type) (m N j : ℕ) (ρ : Spacing) :=
  ∀ a : Signal.Mark, Entry.Output A (TreeJet.Layout.sensor m N ρ j a) → D

variable {A κ : Type} [Fintype A] {m N j B n i : ℕ} {R ρ τ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}

def batch {D : Type} [CommMonoid D] (p : Site) (τ r : Spacing)
    (f : Readout A D m N j ρ) (w : Word) (x : Fin w.length → Point 2)
    (o : ∀ l, Entry.Output A (array m N j p ρ τ r w x l)) :=
  ∏ l, f (mark p τ r (x l) (w.label l)) (o l)

namespace Context

variable (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ)

local notation "a" => level F.ratio r i
local notation "U" => TreeJet.Layout.inner m (j^N) (height R a) p
local notation "V" => TreeJet.Layout.outer m (j^N) (height R a) p

def frontBundle (z : κ) (w : (b.inner z).support) :
    Entry.Bundle K j (j*Entry.cost N j) ↑U (h.front hi z w).read :=
  (h.front hi z w).bundle (Nat.mul_le_mul_right _ ((Fintype.card_fin _).trans_le (h.left z w)))

def rearBundle (z : κ) (w : (b.outer z).support) :
    Entry.Bundle K j (j*Entry.cost N j) (V : Set Site)ᶜ (h.rear hi z w).read :=
  (h.rear hi z w).bundle (Nat.mul_le_mul_right _ ((Fintype.card_fin _).trans_le (h.right z w)))

def inside (z : κ) : Menu (↥(domain m j) → A) where
  ι := ↥(b.inner z).support
  alphabet w := ∀ l, Entry.Output A (array m N j p ρ b.unit a w.val.val w.val.val.point l)
  p w := (h.front hi z w).read
  w w := b.inner z w.val
  f w := batch p b.unit a f w.val.val w.val.val.point
  g w := batch p b.unit a g w.val.val w.val.val.point

def outside (z : κ) : Menu (↥(domain m j) → A) where
  ι := ↥(b.outer z).support
  alphabet w := ∀ l, Entry.Output A (array m N j p ρ b.unit a w.val.val w.val.val.outer l)
  p w := (h.rear hi z w).read
  w w := b.outer z w.val * (w.val.val.scale b.base)⁻¹
  f w := batch p b.unit a f w.val.val w.val.val.outer
  g w := batch p b.unit a g w.val.val w.val.val.outer

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
