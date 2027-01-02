module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Side

/-! Read a physical edge on the printed template indices of this
frame. The dual is evaluated at this wall before changing basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries TrivSqZeroExt
open Network.Flow.Mark (Book)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {s : Shape}
    (b : Book κ) (i : Chain s) (l : ℕ)
    (u v : Slot (Atom s) (Key s κ) → Direction)
    (A P : Program (Atom s) (Key s κ))

def projected (E : Flow.Ends κ) (G : Matrix κ κ Direction) :=
  (right E)ᵀ * G * left E

omit [DecidableEq κ] in
theorem projected_term (G : Matrix κ κ Direction) (h : Multiset (Atom s) → Direction)
    (inside : Bool)
    (hu : ∀ a c, u (.inr (i,l,a,c)) = G a c)
    (hv : ∀ a c, v (.inr (i,l,a,c)) = -(G * ((b.scheme s).wall i l).matrix C h * G) a c)
    (E : Flow.Ends κ) (he : E = b.ends) :
    side u v ((b.scheme s).wall i l) A P inside =
      term (projected E G) (panelMatrix i l E h)
        (fun a => cap i l u v u A (E.inner a))
        (fun a => cap i l u v u P (E.outer a))
        (fun a => cap i l u v v A (E.inner a))
        (fun a => cap i l u v v P (E.outer a)) inside := by
  subst E
  rw [side_term _ _ _ _ _ _ G _ hu hv,pair_matrix,projected,← term_matrix]
  have hx := inside_vector b i l u v u A
  have hy := outside_vector b i l u v u P
  simp only [state_finish] at hx hy
  unfold root
  rw [hx,hy,inside_vector b i l u v v A,outside_vector b i l u v v P]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
