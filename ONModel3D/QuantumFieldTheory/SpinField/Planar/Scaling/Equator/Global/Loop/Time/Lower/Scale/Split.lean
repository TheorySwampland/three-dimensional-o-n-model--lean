module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Annulus

/-! Preserve both one-sided split inclusions needed for paired apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse

theorem split (h : TypeI.LocalSplit (planeNet N)) (s : ℝ) :
    TypeI.LocalSplit (planeNet (units N s)) := by
  intro U V ho hi
  rw [plane_smul,plane_smul]
  exact h (ho.smul₀ (exp_pos s).ne') (inside hi s)

theorem thick (h : TypeI.ThickDual (planeNet N)) (s : ℝ) :
    TypeI.ThickDual (planeNet (units N s)) := by
  intro A B D W V ho hb hd hw hv
  have hs := (exp_pos s).ne'
  rw [plane_smul,plane_smul,plane_smul,smul_set_sdiff₀ hs,← closure_smul₀' hs]
  exact h (ho.smul₀ hs) (inside hb s) (inside hd s) (inside hw s) (inside hv s)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
