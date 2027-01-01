module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Pays

/-! Apply the registered packet to the selected family within its
hole. The continuation is pulled back before the terminal family
is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

variable [Fintype κ] [Algebra ℝ J]

open QFTInfra.Foundation (radius)

theorem Pays.packet (h : Pays b L D F χ C a U r x) (hf : Fit F)
    (hc : Rate χ C a) {q : Sphere} (hq : OnGrid F q) (n : ℕ)
    (hs : ∀ i, U i → radius (i.center-q.1)+F.protect*i.last F.ratio.val < q.2.val/F.protect)
    (h₁ : All V (ring q n)) (h₂ : ∀ i, U i → V i) :
    Pays b L D F χ C a V (C*a^n*r) (b.packet L D F.ratio q x n) := by
  rw [← packet_apply]
  refine h.along _ ?_
  intro y hy
  rw [packet_apply]
  exact hy.packet hf hc hq n hs h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
