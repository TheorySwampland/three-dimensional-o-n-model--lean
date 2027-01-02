module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Distinct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Native

/-! Evaluate the actual linked graph of native plain words as the single ordered kernel with precisely the reflected polynomial insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open Finset Critical Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Initial.Window (encoded)
open Reverse (Native Outside pins)
open Lens (Away View)
open Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : Spacing}
    {v : View F c r.val} {U R : ℝ} {M : Projection.Registration.Model F}
    {g h : Graph}

theorem injective (hn : Native g) (hf : Fit F) (hg : Away v M U R g) :
    Function.Injective fun i => (pins g i).1 := by
  have hc := Projection.MarkStep.Top.own (M := M) hg.full.internal hn.pole_eq
  have hl := Projection.Registration.Patch.Cut.legal hf hg.full.toPacked Atlas.north_norm hc
  rw [hn.present] at hl
  have he : (fun i => (pins g i).1) = fun i => (g.word.2 i).center := by
    funext i
    unfold pins
    cases g.word.2 i <;> rfl
  rw [he]
  exact (Mark.plain_interior hf hl hn.plain).2

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)

set_option maxHeartbeats 1300000 in
theorem linked (hf : Fit F) (hu : 0 < U)
    (ha : Native g) (hb : Native h) (hg : Away v M U R g) (hh : Away v M U R h) :
    Lens.linked p v g h = Mobius.Table.value p.K
      (encoded p.δ g.word * opposite c r p.δ (encoded p.δ h.word)) := by
  rw [Reverse.linked p hf hu ha hb hg hh]
  exact raw p.K p.δ (r := r) (ha.outside hu hg) (hb.outside hu hh)
    (injective ha hf hg) (injective hb hf hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
