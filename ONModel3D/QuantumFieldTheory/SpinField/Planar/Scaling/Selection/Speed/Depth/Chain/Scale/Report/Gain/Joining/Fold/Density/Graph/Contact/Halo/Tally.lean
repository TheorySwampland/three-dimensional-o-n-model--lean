module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Average

/-! A single slot of the annular tally retains its outer half discount and the measured unit change. All other auxiliary prices have canceled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Symbol)
open Time (Timed Priced Margin)
open scoped Topology Classical

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {τ : ℝ}
    {a : P → ℝ} {S : F.Quantity o P}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

open Time (stretch)
variable {b : P → ℝ} {Y : F.Quantity o (P × ℕ)}
    (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_tally (h : Timed F τ (stretch b) Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (c : Flow.Weight P) (G : F.Quantity o ℕ) (hG : G.weight = Flow.Weight.one) (p : P) :
    slot (h.tally hτ c G hG) T u n p =
    ∫ j : ℕ, (1/2:ℝ)^j * (Flow.Weight.trim Y.weight (c.pull Prod.fst measurable_fst)
      (fun z => F.puff z.2) F.bound (p,j) * slot h T u n (p,j) * G.map T (u,j)) ∂Measure.count := by
  erw [Timed.tally,slot_integral]
  refine integral_congr_ae (.of_forall fun j => ?_)
  dsimp only
  erw [slot_weigh,slot_scale]
  change _ * (_ * (1 * G.map T (u,j))) = _
  rw [one_mul]
  rfl

theorem slot_tally_paid (h : Timed F τ (stretch b) Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (c : Flow.Weight P) (G : F.Quantity o ℕ) (hG : G.weight = Flow.Weight.one) (p : P)
    (hp : ∀ j, Flow.Weight.Pays Y.weight (c.pull Prod.fst measurable_fst)
      (fun z => F.puff z.2) F.bound (p,j)) :
    slot (h.tally hτ c G hG) T u n p =
      ∫ j : ℕ, (1/2:ℝ)^j * (F.puff j * slot h T u n (p,j) * G.map T (u,j)) ∂Measure.count := by
  rw [slot_tally]
  refine integral_congr_ae (.of_forall fun j => ?_)
  dsimp only
  rw [Flow.Weight.trim_eq (hp j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
