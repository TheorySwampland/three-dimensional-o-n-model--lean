module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Pairing

/-! The same spatial transfer for a pair of marked horizontal
faces and for a pair of ordinary joins to fixed neighbouring rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Matrix Finset
open scoped Classical

variable (n : ℕ) (T d h : ℕ+)

theorem strip_cover (p q : Label n T.val d) :
    pairing (strip n T d ^ h.val) (retain p) (retain q) =
      ∑ u : Rect n T.val d h, cylinder u * cover p (horizontal u false) *
        cover q (horizontal u true) := by
  rw [pairing_kernel (X := Rect n T.val d h) _ cylinder (fun u => openEdge (horizontal u false))
    (fun u => openEdge (horizontal u true)) (strip_pow n T d h)]
  simp only [attach]

theorem strip_join (x y : Line n T.val d) :
    pairing (strip n T d ^ h.val) (openEdge x) (openEdge y) =
      ∑ u : Rect n T.val d h, cylinder u * Space.join (horizontal u false) x *
        Space.join (horizontal u true) y := by
  rw [pairing_kernel (X := Rect n T.val d h) _ cylinder (fun u => openEdge (horizontal u false))
    (fun u => openEdge (horizontal u true)) (strip_pow n T d h)]
  simp only [link]

theorem strip_hermitian : (strip n T d ^ h.val).IsHermitian :=
  (strip_data n T d).1.isHermitian.pow _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
