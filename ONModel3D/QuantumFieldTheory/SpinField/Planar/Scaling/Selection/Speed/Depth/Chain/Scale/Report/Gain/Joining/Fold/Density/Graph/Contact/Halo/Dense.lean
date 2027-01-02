module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Average

/-! Under the actual mass and pointwise price estimates the slot of a density integral is the integral of the slots. Points outside the support require no price estimate. -/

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

open QFTInfra.Foundation (Point)
open Frame (Place)

variable {r : ℕ} {E : F.Quantity o (Place r)}
    {d : Place r → ℝ} {b : Q × Fin r → ℝ} {σ : Q → Flow.Family}
    {U : Set (Q × Point 2)}
    (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_denseAt (h : Timed F τ d E) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hE : E.weight = F.placed r) (m : ℕ) (hσ : Measurable σ) (hU : MeasurableSet U)
    (A : Q → ℝ) (hA : Measurable A) (hA' : ∀ q, 0 < A q) (c : Flow.Weight Q)
    (hd : Measurable d) (hb : Measurable b) (hp : ∀ p, 0 < b p) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p y, (p.1,y) ∈ U → |d (F.spot m σ (p,y))| ≤ C*b p)
    (p : Q × Fin r) (hf : Flow.Fair volume (F.grain m σ U) (A ∘ Prod.fst) F.bound p)
    (hw : ∀ y, (p.1,y) ∈ U →
      Flow.Weight.Pays ((F.placed r).pull (F.spot m σ) (F.measurable_place m hσ))
        ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst) (fun _ => 1)
          F.bound (p,y)) :
    slot (h.denseAt hτ hE m hσ hU A hA hA' c hd hb hp hC hc) T u n p =
      ∫ y, F.grain m σ U (p,y) * slot h T u n (F.spot m σ (p,y)) := by
  unfold Timed.denseAt
  erw [slot_average T u n _ _ _ _ _ _ _ _ p hf]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : (p.1,y) ∈ U
  · erw [slot_scale,slot_pull,F.spot_weight hE m hσ,
      Flow.Weight.trim_eq (hw y hy),one_mul]
  have he : F.grain m σ U (p,y) = 0 := by
    rw [Frame.grain,Set.indicator_of_notMem hy]
  rw [he,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
