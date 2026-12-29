module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Exhaust
public import UniqueCFT.Entropy.Pulse.Net
import UniqueCFT.Entropy.Planar.Development
import UniqueCFT.Entropy.Pulse.Hull
import UniqueCFT.Entropy.Pulse.Exhaustion

/-! Spacetime isotony supplies a planar exhaustion of each arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter Set
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exhaust spacetime first and then choose a planar subwindow.
This requires no gluing assumption at a circular seam. -/
theorem exhausts (N : Net H) (Ω : H) : Exhausts Ω (planeNet N) := by
  intro A ha D
  obtain ⟨V,_,hc,hv,hN⟩ := exists_exhaustion N (isOpen_develop ha)
  choose B hb _ hs hi using fun n => interior_development ha (hc n) (hv n)
  refine ⟨B,hb,hs,limitHull.inner ?_ (fun n => join_mono le_rfl
    (planeNet_monotone N (subset_closure.trans (hs n)))) Ω⟩
  refine join_le.mpr ⟨limitHull.eventual (.of_forall fun _ => le_join_left _ _),?_⟩
  rw [planeNet_open N ha]
  apply hN.trans
  refine limitHull.mono fun n => le_trans ?_ (le_join_right _ _)
  rw [planeNet_open N (hb n)]
  exact N.mono (subset_closure.trans (hi n))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
