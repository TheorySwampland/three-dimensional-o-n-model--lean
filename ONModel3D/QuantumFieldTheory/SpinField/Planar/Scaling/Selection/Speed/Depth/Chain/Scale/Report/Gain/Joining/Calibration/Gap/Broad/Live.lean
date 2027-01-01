module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Plain

/-! The charged physical step is narrow enough for the first attachment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Release
open Symmetry.Cube (probe Cover)
open Network Network.Flow Finset
open Letter.Period.Magnetic
open Report (Step Mode Active tile site site_mem site_inj center center_gap grow)
open Packing (nearest_le)
open Slot (Room Mass)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {m M N : ℕ}
    {u γ Δ σ : ℝ} {η : Wide}
    (S : Step F u Δ σ m A Θ) (b : Bands F m M N u) (hu : 1/3 ≤ u)
    (he : S.r + (tile F m M).val*u ≤ u) (s : Active m S.r)
    (j : Fin s.val.card → Mode A) (k : Fin s.val.card)

local notation "Y" => fan S b hu he s j k
local notation "E" => Mass F u

variable {v₀ : ℝ} (w : Width F u v₀) (hm : 1 ≤ M)

theorem narrow (hc : 2 ≤ S.clearance) : Narrow (fan S b hu he s j k) := by
  intro i hi
  change S.depth s j i ≠ 0 at hi
  intro l hil
  change (tile F m (S.depth s j i)).val ≤ (u)*‖Report.center (site s.val i) - Report.center (site s.val l)‖
  rw [center_gap]
  have hd : S.depth s j i = S.grading.depth s.val (site s.val i) := by
    unfold Step.depth Report.Grading.select at hi ⊢
    split
    · rfl
    next h => exact (hi (ite_eq_right h)).elim
  have hm : S.grading.fraction ≤ u := by
    linarith only [S.region.side,mul_le_mul_of_nonneg_right hc S.grading.positive.le,hu]
  exact (S.grading.enlarged _ _ hd hi).trans
    (mul_le_mul hm (nearest_le _ _ _ (site_mem s.val l) ((site_inj _).ne hil.symm))
      ((inv_pos.mpr (Report.mesh_pos _)).le.trans (Packing.grid_lower _ _))
      (S.grading.positive.le.trans hm))

theorem live_step (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : 2 ≤ S.clearance)
    {v : Table.Map F.Tone} {U : A → E} (hr : Colors h o S v U) (z : E) :
    w.start (fan S b hu he s j k) η h.fit.one hm (probe h o O) (live S s j v U) z =
      Layout.read h o (w.raw (fan S b hu he s j k) hm) O
        (Function.update (raw S s j U) k z ∘ (fan S b hu he s j k).index ((fan S b hu he s j k).future 0)) := by
  refine w.release (fan S b hu he s j k) hm h o hO hi (narrow S b hu he s j k hc)
    (interior S b hu he s j k (by linarith only [hc])) _ _ ?_ ?_ z
  · intro i hh
    change S.depth s j i = 0 at hh
    rw [live,hh,zero]; rfl
  intro i hn
  change S.depth s j i ≠ 0 at hn
  have hx : ∃ c, j i = .inl c := by
    cases hh : j i with
    | inl c => exact ⟨c,rfl⟩
    | inr a => simp [Step.depth,hh,grow,Report.Grading.select] at hn
  obtain ⟨c,hx⟩ := hx
  rw [live,raw,hx,Initial.Step.raw_color]
  exact hr _ hn c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
