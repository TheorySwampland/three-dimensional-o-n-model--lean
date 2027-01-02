module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Thin

/-! Choose the registered price before the center, radius, domain, and locations of both measured rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Critical Spherical
open QFTInfra.Foundation (Point)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Projection.Registration (Model)
open Quote (thin fineLoss fineLoss_pos)
open Lens (Away linked light View)
open Real (exp log)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    (l : Grade.Gain F o) (b : Mark.Book κ) (C A Δ ξ : ℝ)

def boundary (F : Frame κ) := 2*(16*(F.protect*F.period))

def Covers (P : ℝ) : Prop :=
  ∃ B ≥ (1:ℝ), ∀ M : Model F,
    16*(boundary F*F.period) ≤ M.guard → P ≤ M.cost → mark l cold ≤ M.mark →
    ∀ (p : Grade.Raw l b cold C A Δ) {c : Point 2} {r R : ℝ} (v : View F c r),
      r ≤ R → ∀ {g h : Graph}, Away v M (boundary F) R g → Away v M (boundary F) R h →
      |linked p v g h| ≤ B * exp (fineLoss F ξ * log (R/r)) *
        ((light M _ (fineLoss_pos F ξ)).price R g * (light M _ (fineLoss_pos F ξ)).price R h)

theorem Covers.mono {l : Grade.Gain F o} {b : Mark.Book κ} {C A Δ ξ P P' : ℝ}
    (h : Covers l b C A Δ ξ P) (hP : P ≤ P') : Covers l b C A Δ ξ P' := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun M hg hp => h M hg (hP.trans hp)⟩

def reserve :=
  if h : ∃ P, Covers l b C A Δ ξ P then h.choose else 1

theorem covers (hf : Fit F) (he : F.ends = b.ends)
    (hu : F.protect ≤ boundary F) (hF : Fit {F with protect := boundary F}) :
    Covers l b C A Δ ξ (reserve l b C A Δ ξ) := by
  obtain ⟨e,he',h⟩ := Lens.prepared l b hf he hu hF le_rfl (fineLoss_pos F ξ)
  obtain ⟨P,_,B,hB,hP⟩ := h cold he'.le C A Δ
  have hs : ∃ P, Covers l b C A Δ ξ P := ⟨P,B,hB,hP⟩
  rw [reserve,dite_eq_left hs]
  exact hs.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
