module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Raw

/-! Combine the two exposed hemispheres with their common middle graph. The physical expectation is taken once on the three factors together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph lift)
open Spherical.Mixed.Magnetic.Raw (agree globalAt independence)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch
open Spherical.Projection.Registration.Patch.Cut (Packed OpenAt)
open Lens (pole pole_norm)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {g h J : Graph}

theorem both (hg : Separated M J g) (hh : Separated M J h) :
    Separated M J (union g h) := by
  intro i j
  obtain ⟨⟨b,j⟩,rfl⟩ := (Projection.Registration.position (Projection.Registration.Patch.pair g h)).surjective j
  simp only [union,Projection.Registration.pool_point,Projection.Registration.pool_final]
  cases b
  · exact hg i j
  exact hh i j

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C A Δ : ℝ} {z : Atlas.Space}
    (p : Grade.Raw l b η C A Δ)

def triple (J : Graph) (z : Atlas.Space) (x y : Space ℝ) :=
  p.L (J.state z b p.L p.D F *
    (lift ℝ (pole true) z x * lift ℝ (pole false) z y))

set_option maxHeartbeats 1200000 in
theorem evaluate (hf : Fit F) (hz : ‖z‖ = 1)
    (hj : Packed M J) (hg : Packed M g) (hh : Packed M h)
    (ha : Separated M g h) (hs : Separated M J g) (ht : Separated M J h)
    (hc : OpenAt M z J) (h₁ : OpenAt M z g) (h₂ : OpenAt M z h)
    (h₃ : OpenAt M (pole true) g) (h₄ : OpenAt M (pole false) h) :
    triple p J z (g.state (pole true) b p.L p.D F) (h.state (pole false) b p.L p.D F) =
      globalAt p M (union J (union g h)) := by
  have hu := hg.union hh ha
  have hv := hj.union hu (both hs ht)
  have he := Graph.carries_state b p.D hf hg.safety M.spacing hg.internal
    (pole_norm true) h₃ hz h₁ (agree p.exchangeable p.continuous p.conformal (pole_norm true) hz)
  have hk := Graph.carries_state b p.D hf hh.safety M.spacing hh.internal
    (pole_norm false) h₄ hz h₂ (agree p.exchangeable p.continuous p.conformal (pole_norm false) hz)
  have hd := Projection.Registration.Patch.Cut.combine h₁ h₂
  refine Eq.trans ?_ (independence p hf hv.safety M.spacing hv.internal hz
    (Projection.Registration.Patch.Cut.combine hc hd) hv.small).symm
  rw [triple,Graph.value,Projection.Registration.Patch.Cut.factorize b p.L p.D hf hj hu
    (both hs ht) hz hc hd,Projection.Registration.Patch.Cut.factorize b p.L p.D hf hg hh ha
      hz h₁ h₂,Grade.Raw.L,he.2,hk.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
