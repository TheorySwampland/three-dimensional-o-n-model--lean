module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Step

/-! The reported step provides all conditions for releasing the
outer slots in every fan. -/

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

theorem interior (hc : 1 < S.clearance) : Interior (fan S b hu he s j k) := by
  intro i _
  have hp := (Report.Region.scale s.val (fun i => grow (j i)) S.grading i).property
  exact (add_lt_add_right (lt_mul_of_one_lt_right hp hc) _).trans_le
    (S.region.boundary s.val (mem_powerset.mp s.property) (fun i => grow (j i)) i)

theorem step (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : 1 < S.clearance) {a : ℕ} (ha : a ≤ M)
    {v : Table.Map F.Tone} {U : A → E} (hr : Colors h o S v U) (z : E) :
    (fan S b hu he s j k).observe η h.fit.one (probe h o O) (live S s j v U) a z =
      Symmetry.Cube.read h o ((fan S b hu he s j k).raw ha) O
        (Function.update (raw S s j U) k z ∘ (fan S b hu he s j k).index ((fan S b hu he s j k).future a)) := by
  refine release (fan S b hu he s j k) h o hO hi (clear S b hu he s j k hc.le) (interior S b hu he s j k hc) ha _ _ ?_ ?_ z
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
