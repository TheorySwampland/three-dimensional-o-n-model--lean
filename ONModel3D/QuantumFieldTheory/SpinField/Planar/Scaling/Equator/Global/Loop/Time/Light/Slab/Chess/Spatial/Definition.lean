module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer

/-! # A spatial model whose spins are periodic time columns -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open scoped ComplexOrder

abbrev SpinRow (n : ℕ) (L : ℕ+) := ZMod L.val → Angular.Bits n

/-- One spatial site contributes all time bonds of its column, with horizontal
bonds joining columns at each common time. -/
def spatial (n : ℕ) (L : ℕ+) : Model (SpinRow n L) where
  atom x := ∏ t, (Fintype.card (Angular.Bits n) : ℝ)⁻¹ *
    Kernel.bond betaChi (Angular.canonical n (x t)) (Angular.canonical n (x (t+1)))
  bond := Kernel.vertical (B := ZMod L.val) betaChi (Angular.canonical n)
  atom_nonneg _ := Finset.prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le
  bond_nonneg _ _ := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  gram := Kernel.vertical_posSemidef betaChi_pos.le (Angular.canonical n)

/-- Read the torus as a spatial array of complete time columns. -/
def repack (n : ℕ) (L b d : ℕ+) :
    (Cylinder.High.Torus L b d → Angular.Bits n) ≃ Field (SpinRow n L) b.val d.val where
  toFun u i j t := u (t,i,j)
  invFun x p := x p.2.1 p.2.2 p.1
  left_inv _ := rfl
  right_inv _ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
