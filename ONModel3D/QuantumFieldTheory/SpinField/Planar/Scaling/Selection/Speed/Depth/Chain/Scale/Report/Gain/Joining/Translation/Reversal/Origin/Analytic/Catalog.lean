module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Front

/-! Price the finite set of reflected templates simultaneously. This uses only the analytic multipliers of the measured arc and the common density bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Network Network.Flow
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Network.Flow.Room (core_enclosure Proper)
open Joining.Translation.Interior.Reflection (multiplierCurve)
open scoped Classical

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F G : Frame κ} {o : F.Tables} {T : Tuning κ} {W : Flow.Family → ℝ} {d : ℕ}
    {η : Wide} {ξ : (Fin d → ℝ) → Table.Map F.Tone} {γ : ℝ → Fin d → ℝ}
    (S : F.Solvable τ T d o W)
    (hf : Fit F) (hp : Slot.Placement F (1/3))
    {p : Flow.Family → Flow.Sphere → ℝ → ℝ} {c K B R L A : ℝ}

set_option maxHeartbeats 1700000

local notation "I₀" => (κ × κ × Fin F.ends.count)

def Catalog (η : Wide) (ξ : (Fin d → ℝ) → Table.Map F.Tone) (γ : ℝ → Fin d → ℝ)
    (S : F.Solvable τ T d o W) (hf : Fit F)
    (p : Flow.Family → Flow.Sphere → ℝ → ℝ) (R L A : ℝ) : Prop :=
  ∀ (i j : κ) (k : Fin F.ends.count), Reflected F p (F.lowWord k)
    (fun h => multiplierCurve η ξ γ S hf h i j) R L A

include hf hp in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem low_proper (k : Fin F.ends.count) : Proper F (F.lowWord k) := by
  have hh := core_enclosure hf hp (q := Network.Flow.Frame.unit)
    ⟨0,(zpow_zero _).symm⟩ k
  exact hh.proper

include hp in
theorem catalog {V : Type} {p : V → Flow.Family → Flow.Sphere → ℝ → ℝ}
    {γ : V → ℝ → Fin d → ℝ} (hk : 1 ≤ K) (hb : 0 ≤ B) (hc : 0 < c)
    (hP : ∀ i, InsertionBound F G η c K B (p i))
    (ha : ∀ (i j : κ) (k : Fin F.ends.count) {x : Point 2} {s : Spacing}
      (h : Joining.Translation.Interior.Reflection.Units F (F.lowWord k) x s),
        ∃ C ≥ (1:ℝ), ∀ u, Budget (multiplierCurve η ξ (γ u) S hf h i j) C C) :
    ∃ R L A : ℝ, 1 ≤ R ∧ 1 ≤ L ∧ 0 ≤ A ∧ ∀ u, Catalog η ξ (γ u) S hf (p u) R L A := by
  have hi (i : I₀) := reflected_image hk hb hc hP hf
    (O := F.lowWord i.2.2) (f := fun u {_x} {_s} h => multiplierCurve η ξ (γ u) S hf h i.1 i.2.1)
    (Mark.plain_interior hf (low_proper hf hp i.2.2).legal (F.lowWord_plain _)).2
    (fun h => ha _ _ _ h)
  choose r l a hr hl h₀ h using hi
  obtain ⟨r₀,hr₀⟩ := (Set.finite_range r).bddAbove
  obtain ⟨l₀,hl₀⟩ := (Set.finite_range l).bddAbove
  obtain ⟨a₀,ha₀⟩ := (Set.finite_range a).bddAbove
  refine ⟨max 1 r₀,max 1 l₀,max 0 a₀,le_max_left ..,le_max_left ..,le_max_left ..,fun v i j k => ?_⟩
  let u : I₀ := (i,j,k)
  exact (h u v).mono (hl u) (h₀ u) ((hr₀ ⟨u,rfl⟩).trans (le_max_right ..))
    ((hl₀ ⟨u,rfl⟩).trans (le_max_right ..)) ((ha₀ ⟨u,rfl⟩).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
