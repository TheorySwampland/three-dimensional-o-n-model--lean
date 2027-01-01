module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Packet.Index

/-! Use the actual permutation induced by each pair of enumerations under a signed motion. -/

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

def packetEquiv (g : Group3) (D : Finset (Finset Site)) :
    ↥D ≃ ↥(packet g D) :=
  Equiv.ofBijective (fun X => ⟨rotate g X.val,mem_image_of_mem _ X.property⟩)
    ⟨fun _ _ h => Subtype.ext (rotate_injective g (congrArg Subtype.val h)),fun j => by
      obtain ⟨X,hX,hj⟩ := mem_image.mp j.property
      exact ⟨⟨X,hX⟩,Subtype.ext hj⟩⟩

def order (g : Group3) (h : Packet H D) : Fin D.card ≃ Fin (packet g D).card :=
  (h.enumerate.trans (packetEquiv g D)).trans (rotated g h).enumerate.symm

theorem site_order (g : Group3) (h : Packet H D) (i : Fin D.card) :
    Cluster.site (rotated g h) (order g h i) = rotate g (Cluster.site h i) := by
  rw [Cluster.site,show order g h i =
    (rotated g h).enumerate.symm (packetEquiv g D (h.enumerate i)) from rfl,
    Equiv.apply_symm_apply]
  rfl

theorem anchor_isolated (g : Group3) (h : Isolated m H D X) :
    Register.anchor (rotate g X) = site g.1 (Register.anchor X) := by
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h.1
  rw [rotate,image_singleton,Register.anchor_singleton,Register.anchor_singleton]

theorem zoom_rotate (g : Group3) (F : Frame κ) (a m : ℕ) (H : ℝ)
    (D : Finset (Finset Site)) (X : Finset Site) :
    Register.zoom F a m H (packet g D) (rotate g X) = Register.zoom F a m H D X := by
  simp only [Register.zoom,isolated]

theorem origin_rotate (g : Group3) (m : ℕ) (H r : ℝ) (D : Finset (Finset Site))
    (X : Finset Site) :
    Register.origin m H r (packet g D) (rotate g X) =
      point_linear g.1 (Register.origin m H r D X) := by
  simp only [Register.origin,isolated]
  by_cases hi : Isolated m H D X
  · rw [ite_eq_left hi,ite_eq_left hi,anchor_isolated g hi,Register.fine,Register.fine,
      map_smul,map_smul,point_linear_apply,embed_site]
  rw [ite_eq_right hi,ite_eq_right hi,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
