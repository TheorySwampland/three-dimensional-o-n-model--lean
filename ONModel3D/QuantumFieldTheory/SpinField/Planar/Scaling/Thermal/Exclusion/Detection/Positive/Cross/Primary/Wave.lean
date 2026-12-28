module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Flow

/-! Start from the single measured unit plane. The translated
point remains in the terminal range at every later cut because
the same near source has bounded prediction on smaller boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (RegularHeat)
open Delete.Exterior (Motion System PlaneLimit)
open Cross.Ratio (step frame)
open Signed (Realization)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {t b : ℝ} {J : ℕ} {χ ψ : P.Charge}
  {R : Requirement P l N} (Y : Realization (frame A G) χ ψ R)

theorem initial (hu : terminal χ (G.terminal 1) = P.ground χ) :
    PlaneLimit A (P.bottom χ) Y.K 1 (G.terminal 1 (P.ground χ)) := by
  intro p hp
  have he := Y.retained.aligned.physical Y.point 0 (u := p) (by rwa [zpow_zero])
  have hv := (Ratio.output Y.A.unit).trans (Ratio.output hu).symm
  simpa only [Delete.Exterior.planeSignal,zpow_zero,Real.one_rpow,one_smul,Ratio.lift A G one_pos,G.identity,hv] using he

include Y in
theorem preimage [l.NeBot] (h : System A G N J b) (hn : Tendsto N l atTop)
    (hh : RegularHeat P) (hu : terminal χ (G.terminal 1) = P.ground χ) (ht : 1 < t) :
    ∃ x : P.E, flow G t (G.terminal 1 (P.ground χ)) = G.terminal 1 x := by
  have hs := sub_pos.mpr ht
  have hp := (initial Y hu).later hn one_pos ht (D := A)
    (y := step G (t-1) (G.terminal 1 (P.ground χ)))
    (fun _ he => Ratio.transfer h hn hh hs he _)
  obtain ⟨x,hx⟩ := range h hn Y.inner Y.near (zero_lt_one.trans ht) hp
  refine ⟨x,?_⟩
  rw [flow,ContinuousLinearMap.comp_apply,← hx,undo G (zero_lt_one.trans ht)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
