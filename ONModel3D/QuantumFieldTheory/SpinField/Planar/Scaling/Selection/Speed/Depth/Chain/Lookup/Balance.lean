module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Normalize

/-! The marginal on the two marker bits transforms independently of
the other letters. This is preserved when a fresh panel of private
coins is used after normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Stress Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Signed joined read_eq)
open Tag (Bits Color marginal)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J A : Type} [Fintype A]

def action (I J : Type) (g : Color) : Signed (Tag.Slot I J) :=
  let u : Signed (Fin 2) := ⟨g.perm, g.negative⟩
  joined (Signed.pair (1 : Equiv.Perm (Option I)) u) (Signed.pair (1 : Equiv.Perm J) u)

def Balanced (D : (Tag.Slot I J → ℝ) → Law (A × Bits)) : Prop :=
  ∀ (g : Color) (x : Tag.Slot I J → ℝ),
    g.Carries (marginal (D x)) (marginal (D ((action I J g).vector x)))

variable [Fintype I] [Fintype J] {D : (Tag.Slot I J → ℝ) → Law (A × Bits)}

theorem normalized (J : Type) [Fintype J] (T : Tag.Vector I → Law A) (e : Tag.Gain)
    (t freq : ℝ) : Balanced (Normalize.table J t (Tag.channel e T freq)) := by
  intro g x
  simp only [Normalize.table, Tag.channel, Tag.marginal_response, action, read_eq]
  exact g.carries_law _ _ _

theorem Balanced.harmonic [DecidableEq (Tag.Slot I J)] (h : Balanced D) (n : ℕ) (s : ℝ) :
    Balanced (Harmonic.rule D n s) := by
  intro g x b
  have hv : (action I J g).Compatible (marginal ∘ D) g.bits.symm := h g
  simp only [Harmonic.rule, Tag.marginal_bind]
  exact Signed.harmonic hv n s x b

omit [Fintype I] [Fintype J] in
theorem panel_action (w : Option I → Site → ℝ) (v : J → Site → ℝ)
    (m : ℕ) (z : ℝ) (g : Color) (y : Word Bits m) :
    Tag.panel w v m z (fun i => g.bits (y i)) =
      (action I J g).vector (Tag.panel w v m z y) := by
  funext a
  rcases a with ⟨i,j⟩|⟨i,j⟩
  · exact Tag.reading_move m z g (w i) j y
  · exact Tag.reading_move m z g (v i) j y
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
