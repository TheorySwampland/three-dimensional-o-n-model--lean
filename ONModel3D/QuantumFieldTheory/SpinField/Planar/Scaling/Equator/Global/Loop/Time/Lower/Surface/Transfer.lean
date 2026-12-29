module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement

/-! Transfer matrix approximation, rigid motion and window comparison across open-section equality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open Filter

variable {N : Net H} {Ω : H}

theorem plane_local (hl : Local N.alg) (hc : Notch.Compatible M N) (ho : Notch.Outer M)
    (hm : ∀ D, IsOpen D → Bornology.IsBounded D → Approximable (M D)) :
    PlanarLocal (planeNet N) where
  isotone := planeNet_monotone N
  locality := planeNet_local N hl
  matrix D hd hb := by rw [plane_eq hl hc ho hd]; exact hm D hd hb

theorem plane_rigid (hl : Local N.alg) (hc : Notch.Compatible M N) (ho : Notch.Outer M)
    (hr : PlanarRigid Ω M) : PlanarRigid Ω (planeNet N) := by
  intro θ v
  obtain ⟨u,hΩ,hu⟩ := hr θ v
  refine ⟨u,hΩ,?_⟩
  intro D hd hb
  have ho' : IsOpen ((fun z => rotation θ z - v) ⁻¹' D) := hd.preimage (by fun_prop)
  rw [plane_eq hl hc ho hd,plane_eq hl hc ho ho']
  exact hu D hd hb

theorem plane_enlargement {t : ℕ → ℝ} {l : Filter Light.Index}
    (hl : Local N.alg) (hc : Notch.Compatible M N) (ho : Notch.Outer M)
    (he : Enlargement Ω M t l) : Enlargement Ω (planeNet N) t l := by
  intro ω hω A B X Y ha hb hx hX hy hY hAX hBY hd
  rw [plane_eq hl hc ho hx,plane_eq hl hc ho hy]
  exact he ω hω ha hb hx hX hy hY hAX hBY hd

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
