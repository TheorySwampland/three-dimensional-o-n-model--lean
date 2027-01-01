module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Stage

/-! Release the actual vector one slot at a time while the
transformed table is kept fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full.Step (stage_align stage_open)
open Initial.Step (stage level raw all_level all_stage empty_level empty_stage unchanged
  active_color trivial_stage inactive)
open Report (Step Active Mode colors)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ : ℝ} {η : Wide} {m : ℕ}
    (S : Step F u Δ σ m A Θ) (s : Active m S.r) (j : Fin s.val.card → Mode A)
    {v : Table.Map F.Tone} {Y : A → Mass F u}
    {h : Room F u η γ} {o : F.Tables}

def atStage (v : Table.Map F.Tone) (Y : A → Mass F u) (E : Finset (Fin s.val.card))
    (i : Fin s.val.card) := S.combined v Y (level S s j E i) (j i)

variable (hR : 1 < S.clearance)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hr : Gap.Release.Colors h o S v Y)

include hR hi hr

theorem adjacent (E : Finset (Fin s.val.card)) (i : Fin s.val.card) (hj : i ∉ E) :
    Same h o ((stage S s j (insert i E)).product η h.fit.one h.upper (atStage S s j v Y (insert i E)))
      ((stage S s j E).product η h.fit.one h.upper (atStage S s j v Y E)) := by
  have he : atStage S s j v Y (insert i E) = Function.update (atStage S s j v Y E) i
      (S.combined v Y (level S s j (insert i E) i) (j i)) := by
    funext l
    by_cases hl : l = i
    · subst l; rw [Function.update_self]; rfl
    rw [Function.update_of_ne hl,atStage,atStage,unchanged S s j E hl]
  rw [he]
  by_cases hz : level S s j (insert i E) i = 0
  · have hh : S.combined v Y 0 (j i) = atStage S s j v Y E i := by
      rw [atStage,inactive S s j hj]
    rw [trivial_stage S s j hj hz,hz,hh,Function.update_eq_self]
    exact Same.refl _
  obtain ⟨c,hc⟩ := active_color S s j E hz
  have hh : colors S.mark Y c = atStage S s j v Y E i := by
    rw [atStage,inactive S s j hj,hc,S.combined_zero]
  have ht := replace h o (stage_align S S.region s j hj) hi
    (stage_open S S.region s j hR hz) (atStage S s j v Y E) (hr _ hz c)
  rw [hh,Function.update_eq_self] at ht
  rw [hc]
  exact ht

theorem release :
    Same h o ((S.layout s j).product η h.fit.one h.upper
      (fun i => S.combined v Y (S.depth s j i) (j i)))
      ((Initial.Step.layout S s).product η h.fit.one h.upper (fun i => raw S.mark Y (j i))) := by
  have ht (E : Finset (Fin s.val.card)) :
      Same h o ((stage S s j E).product η h.fit.one h.upper (atStage S s j v Y E))
        ((Initial.Step.layout S s).product η h.fit.one h.upper (fun i => raw S.mark Y (j i))) := by
    induction E using Finset.induction_on with
    | empty =>
      rw [empty_stage]
      have hz : atStage S s j v Y ∅ = fun i => raw S.mark Y (j i) := by
        funext i
        rw [atStage,empty_level,Gap.Release.zero]
      rw [hz]
      exact Same.refl _
    | @insert i E hj ih => exact (adjacent S s j hR hi hr E i hj).trans ih
  have hz : atStage S s j v Y univ = fun i => S.combined v Y (S.depth s j i) (j i) := by
    funext i
    rw [atStage,all_level]
  simpa only [all_stage,hz] using ht univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
