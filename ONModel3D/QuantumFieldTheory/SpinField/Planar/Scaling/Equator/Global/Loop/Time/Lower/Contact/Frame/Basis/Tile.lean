module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.RectangleCollar

/-! Axis-aligned square tiles with a fixed larger control square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Contact (openSquare)

structure Tile where
  z : ℂ
  d : ℝ
  pos : 0 < d

def Tile.small (P : Tile) : Set ℂ := openSquare P.z P.d

def Tile.large (P : Tile) : Set ℂ := openSquare P.z (2*P.d)

/-- Horizontal order points right. Vertical order points down. -/
def Tile.Before (high : Bool) (P Q : Tile) : Prop :=
  if high then Q.z.im + 2*Q.d < P.z.im - 2*P.d
  else P.z.re + 2*P.d < Q.z.re - 2*Q.d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
