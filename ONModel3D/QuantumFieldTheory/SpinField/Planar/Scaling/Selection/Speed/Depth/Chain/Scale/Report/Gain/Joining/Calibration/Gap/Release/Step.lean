module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Whole

/-! The reported step provides all conditions for releasing the
outer slots in every fan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release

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

theorem clear (hc : 1 ≤ S.clearance) : (fan S b hu he s j k).Clear := by
  intro i hi
  change S.depth s j i ≠ 0 at hi
  have ho := Initial.Place.opened S.region hc s.val (mem_powerset.mp s.property)
    (fun i => grow (j i)) i hi
  refine ⟨ho.inside,fun l hil => ?_⟩
  change (tile F m (S.depth s j i)).val ≤ (1-u)*‖Report.center (site s.val i) - Report.center (site s.val l)‖
  rw [center_gap]
  have hd : S.depth s j i = S.grading.depth s.val (site s.val i) := by
    unfold Step.depth Report.Grading.select at hi ⊢
    split
    · rfl
    next h => exact (hi (ite_eq_right h)).elim
  have hm : S.grading.fraction ≤ 1-u := by
    linarith only [S.region.side,le_mul_of_one_le_left S.grading.positive.le hc]
  exact (S.grading.enlarged _ _ hd hi).trans
    (mul_le_mul hm (nearest_le _ _ _ (site_mem s.val l) ((site_inj _).ne hil.symm))
      ((inv_pos.mpr (Report.mesh_pos _)).le.trans (Packing.grid_lower _ _))
      (S.grading.positive.le.trans hm))

def raw (U : A → E) (i : Fin s.val.card) := Initial.Step.raw S.mark U (j i)
def live (v : Table.Map F.Tone) (U : A → E) (i : Fin s.val.card) :=
  S.combined v U (S.depth s j i) (j i)

theorem step (h : Room F u η γ) (o : F.Tables) (l : ℕ)
    {O : Family} (hO : Mark.Book.Remote F O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hc : 1 ≤ S.clearance) {a : ℕ} (ha : a ≤ M)
    {v : Table.Map F.Tone} {U : A → E} (hr : Colors h o S v U) (z : E) :
    (fan S b hu he s j k).observe η h.fit.one (Fan.outer h o l O) (live S s j v U) a z =
      Initial.Place.reading h o l O ((fan S b hu he s j k).raw ha)
        (Function.update (raw S s j U) k z ∘ (fan S b hu he s j k).index ((fan S b hu he s j k).future a)) := by
  refine (fan S b hu he s j k).release h o l hO hi (clear S b hu he s j k hc) ha _ _ ?_ ?_ z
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release
end
