module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Kinematics
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Plane
public import UniqueCFT.Entropy.Pulse.Reversal.Cover
public import UniqueCFT.Entropy.Pulse.Short.Frame

/-! Transport the actual annular split witnesses and use the canonical vacuum boosts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse

theorem inside {A B : Set ℂ} (h : TypeI.Inside A B) (s : ℝ) :
    TypeI.Inside (exp s • A) (exp s • B) := by
  have hs := (exp_pos s).ne'
  refine ⟨h.isOpen.smul₀ hs,?_,?_⟩
  · rw [closure_smul₀' hs]
    exact h.compact.image (continuous_const.smul continuous_id)
  · rw [closure_smul₀' hs]
    exact image_mono h.sub

theorem annular {N : Net H} (ha : TypeI.AnnularSplit (planeNet N)) (s : ℝ) :
    TypeI.AnnularSplit (planeNet (units N s)) := by
  intro A B D W ho hb hd hw
  have hs := (exp_pos s).ne'
  rw [plane_smul,plane_smul,plane_smul,smul_set_sdiff₀ hs,← closure_smul₀' hs]
  exact ha (ho.smul₀ hs) (inside hb s) (inside hd s) (inside hw s)

theorem boosts (K : Kinematics G) : Short.Boosts G.vacuum G.net := by
  intro r hr
  refine ⟨boostAt G.vacuum (G.net.cut 0) r, ?_, K.boost_image r hr⟩
  rw [boostAt_eq G.base]
  exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
