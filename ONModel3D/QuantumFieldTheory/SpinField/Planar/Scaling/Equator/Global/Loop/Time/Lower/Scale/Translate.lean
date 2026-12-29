module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Kinematics
import Mathlib.Tactic.Ring

/-! Conjugating one spatial reflection by vertical null shifts reaches all disk radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

open UniqueCFT.Geometry.Pulse UniqueCFT.Entropy.Pulse

def translated_motion {R₀ : ℝ} (K : Kinematics G)
    (V : RailMotion G.net G.vacuum R₀) (R : ℝ) : RailMotion G.net G.vacuum R where
  op := K.weyl.vertical (R-R₀) * (V.op * K.weyl.vertical (R₀-R))
  fixes := by
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, K.vacuum_vertical,V.fixes]
  image U ho := by
    have he : nullMove 0 0 (R₀-R) = (fun p : Point => p + (0,0,R₀-R)) := by
      funext p
      obtain ⟨q,x,u⟩ := p
      simp [nullMove]
    have hi : IsOpen (nullMove 0 0 (R₀-R) '' U) := by
      rw [he]
      exact (Homeomorph.addRight (0,0,R₀-R)).isOpenMap _ ho
    rw [conjugate_mul,conjugate_mul,K.vertical_image _ _ ho,V.image _ hi,
      K.vertical_image _ _ (isOpen_railFrame _ hi),image_image,image_image]
    apply congrArg G.net.alg
    have hf (p : Point) : nullMove 0 0 (R-R₀) (railFrame R₀ (nullMove 0 0 (R₀-R) p)) =
        railFrame R p := by
      simp [railFrame,nullMove]
      ring
    simp only [hf]

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
