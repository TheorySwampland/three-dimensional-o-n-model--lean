module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Region

/-! Retain the cutoffs of the exterior symbol, including on the empty diagram. The unit growth factor leaves exactly the original bounded kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open Time (Timed Priced Margin Placed)
open QFTInfra.Foundation (Point)
open scoped Topology Classical

variable {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {τ : ℝ}
    {δ : ℝ} {r : ℕ} {E : F.Quantity o (Frame.Place r)}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

variable (T : F.Tables) (u : Wide) (n : ℤ)

variable {μ : Measure Q} [SFinite μ] {v : P × Q → ℝ} {g : P × Q → ℝ} {b : P → ℝ}
    {Y : F.Quantity o (P × Q)} {c : Flow.Weight P} {K : ℝ}

theorem average (h : Timed F τ v Y) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hc : Y.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hK : 0 ≤ K)
    (z : Priced μ (Flow.fairKernel μ g (fun _ => 1) K) v b) (p : P) :
    Touch.Halo.slot (h.average hτ hc hg measurable_const (fun _ => one_pos) hK z) T u n p =
      ∫ y, Flow.fairKernel μ g (fun _ => 1) K (p,y) * Touch.Halo.slot h T u n (p,y) ∂μ := by
  erw [Timed.average,Touch.Halo.slot_rescale,Touch.Halo.slot_average_scale,
    Touch.Halo.slot_integral,one_mul]

variable {d : Frame.Place r → ℝ} {a : Q × Fin r → ℝ} {σ : Q → Flow.Family}
    {U : Set (Q × Point 2)}

theorem dense (h : Timed F τ d E) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hE : E.weight = F.placed r) (m : ℕ) (hσ : Measurable σ) (hU : MeasurableSet U)
    (c : Flow.Weight Q) (hd : Measurable d) (ha : Measurable a) (hp : ∀ p, 0 < a p)
    {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ p y, (p.1,y) ∈ U → |d (F.spot m σ (p,y))| ≤ C*a p)
    (p : Q × Fin r) :
    Touch.Halo.slot (h.denseAt hτ hE m hσ hU (fun _ => 1) measurable_const (fun _ => one_pos)
      c hd ha hp hC hc) T u n p =
      ∫ y, Flow.fairKernel volume (F.grain m σ U) (fun _ => 1) F.bound (p,y) *
        (Weight.trim ((F.placed r).pull (F.spot m σ) (F.measurable_place m hσ))
          ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst)
          (fun _ => 1) F.bound (p,y) * Touch.Halo.slot h T u n (F.spot m σ (p,y))) := by
  unfold Timed.denseAt
  erw [average T u n]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  erw [Touch.Halo.slot_scale,Touch.Halo.slot_pull,F.spot_weight hE m hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
