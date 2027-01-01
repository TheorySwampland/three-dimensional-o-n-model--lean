module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Packet.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.SinglePair

/-! The isolated branch reads one centered slot. All other entries use the corresponding uncompressed support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}

def Corresponds (η : Wide) (g : Group3) (q : ℝ) (x y : Bundle.Pair F u r) :=
  (∀ X, Paired η g (Bundle.view F u r (q^2) X x.1)
      (Bundle.view F u r (q^2) (rotate g X) y.1)) ∧
  ∀ i, Same η (Cube.push g (x.2 i)) (y.2 (site g.1 i))

variable {x y : Bundle.Pair F u r}

theorem corresponding (hx : Balanced η (q^2) x.1)
    (hy : ∀ i, Fixed η (x.2 i)) (hf : x.2 ∈ Bundle.flat Site (Slot.Mass F u)) (g : Group3) :
    Corresponds η g q x x := by
  refine ⟨fun X => hx g X _ rfl,fun i => ?_⟩
  rw [← hf i (site g.1 i)]
  exact hy i g

theorem cast_entry {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = X') (e' : Y = Y')
    (A : G →L[ℝ] Space F u r X) (B : G →L[ℝ] Space F u r Y) (x y : G)
    (h : Paired η g (A x) (B y)) :
    Paired η g (Cluster.castMap e A x) (Cluster.castMap e' B y) := by
  subst X' Y'
  exact h

theorem Corresponds.entry (h : Corresponds η g q x y)
    (m : ℕ) (H : ℝ) (D : Finset (Finset Site)) (X : Finset Site) :
    Paired η g (Cluster.entry F u r q m H D X x)
      (Cluster.entry F u r q m H (packet g D) (rotate g X) y) := by
  by_cases hi : Isolated m H D X
  · rw [Cluster.entry,Cluster.entry,dite_eq_left hi,dite_eq_left (isolated.mpr hi)]
    refine cast_entry _ _ _ _ _ _ ?_
    change Paired η g (Support.toSingle r (x.2 (Register.anchor X)))
      (Support.toSingle r (y.2 (Register.anchor (rotate g X))))
    rw [anchor_isolated g hi]
    exact (h.2 _).single r
  rw [Cluster.entry,Cluster.entry,dite_eq_right hi,dite_eq_right (mt isolated.mp hi)]
  exact cast_entry _ _ _ _ _ _ (h.1 X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
