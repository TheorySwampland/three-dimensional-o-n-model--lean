module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core

/-! Transport each printed label, including the unit and inversion weights, through a signed color change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)
open Eliminate (Label turned turnList)
open Letter.Packet.Field.Annulus.Symmetry (moved factor recolor cube)
open Uniqueness.Rank.Radial

variable {a b : ℝ} {J : Type} [CommRing J] [Algebra ℝ J]

def paint (g : Signed (Fin 2)) (w : Label a b) : Label a b := ⟨recolor g w.val,w.property⟩

theorem turned_paint (g : Signed (Fin 2)) (w : Label a b) : turned (1,g) w = paint g w := by
  refine Subtype.ext ?_
  change moved (1,g) w.val = recolor g w.val
  rw [moved,show (1,g).1 = (1 : Recovery.Letter.Restart.Symmetry.Space) from rfl,
    map_one,Cube.word_one]

def repaint (g : Signed (Fin 2)) (p : Pattern) : Pattern := ⟨p.size,p.point,g.perm ∘ p.color⟩

theorem sign_pattern (J : Type) [CommRing J] [Algebra ℝ J] (g : Signed (Fin 2))
    (p : Pattern) (τ : Spacing) (q : Sphere) :
    sign J g (word J (p.at τ q)) =
      algebraMap ℝ J (factor g p.color) • word J ((repaint g p).at τ q) := by
  rw [word,map_prod]
  simp only [sign_token,Finset.prod_smul,factor,map_prod]
  rfl

def direct (J : Type) [CommRing J] [Algebra ℝ J] (Δ : ℝ) (τ : Spacing) (q : Sphere)
    (w : Label a b) : Space J :=
  algebraMap ℝ J ((Pattern.direct w).stripUnit Δ τ) • word J ((Pattern.direct w).at τ q)

def inverted (J : Type) [CommRing J] [Algebra ℝ J] (Δ : ℝ) (τ : Spacing) (q : Sphere)
    (w : Mobius.Table.Outside) : Space J :=
  algebraMap ℝ J (Pattern.reflectFactor w Δ * (Pattern.inverted w).stripUnit Δ τ) •
    word J ((Pattern.inverted w).at τ q)

def Respects (g : Signed (Fin 2)) (f : Label a b → Space J) : Prop :=
  ∀ w, sign J g (f w) = algebraMap ℝ J (factor g w.val.label) • f (turned (1,g) w)

theorem respects_direct (g : Signed (Fin 2)) (Δ : ℝ) (τ : Spacing) (q : Sphere) :
    Respects g (direct (a := a) (b := b) J Δ τ q) := by
  intro w
  rw [turned_paint,direct,direct,map_smul,sign_pattern,smul_comm]
  rfl

theorem respects_inverted (g : Signed (Fin 2)) (Δ : ℝ) (τ : Spacing) (q : Sphere) :
    Respects g (inverted J Δ τ q) := by
  intro w
  rw [turned_paint,inverted,inverted,map_smul,sign_pattern,smul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
