module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Spot
import Mathlib.Tactic.FieldSimp

/-! Each exterior slot is the counting integral of its traced annuli. The half discount and the marked-sphere normalization cancel against the constant reciprocal power in the exterior symbol. -/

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

open Network.Flow (Sphere)
open Flow.Room (Ample)
open Real (log)

variable {N : Tuning κ} {b : Q → ℝ} {σ : Q × ℕ → Flow.Family} {q : Q → Sphere}
    (h : Margin F δ) (h₀ : Placed (Time.discount F δ) E) (hE : E.weight = F.placed r)

def trace (N : Tuning κ) (c : Option (Fin F.ends.count)) (i : Fin r) :=
  ∫ j : ℕ, (∫ y, kernel F N c j ((),y) * (keep F N c j y *
    Touch.Halo.slot h₀ T u n ((hull F N c j y).1,(hull F N c j y).2,i))) ∂Measure.count

omit [MeasurableSpace Q] in
theorem flat (o : F.Tables) (j : ℕ) (x : ℝ) :
    (1/2:ℝ)^j * (F.puff j * x * (F.flat o).map T (u,j)) = x := by
  change (1/2:ℝ)^j * (2^j * F.ratio.val^j * x * (F.ratio.val^j)⁻¹) = x
  rw [one_div,inv_pow]
  field_simp [(pow_pos F.ratio.property j).ne']

theorem exterior (a : Ample F N F.bound) (hf : Flow.Fit F) (hσ : Measurable σ)
    (hq : Measurable q) (d : ℕ) (hb : Measurable b)
    (hC : ∀ p y, (p,y) ∈ F.beyond N q d →
      |log (Flow.clearance (σ p) y)| ≤ Time.reachCost F N d+b p.1+p.2*log F.ratio.val)
    (c : Option (Fin F.ends.count)) (p : Q) (i : Fin r) (hu : q p = Frame.unit)
    (hs : ∀ j, σ (p,j) = scene F c Frame.unit j)
    (hR : ∀ j y, (((p,j),y) ∈ F.beyond N q d) ↔ y ∈ region F N c j) :
    Touch.Halo.slot (h.exterior N h₀ hE (F.flat o) rfl hσ hq d Weight.one hb hC) T u n (p,i) =
      trace T u n h₀ N c i := by
  let β := fun v : Q × ℕ => Flow.pad (σ v) (q v.1)
  have hβ : Measurable β := Flow.measurable_pad.comp (hσ.prodMk (hq.comp measurable_fst))
  have he (j : ℕ) : β (p,j) = Flow.pad (scene F c Frame.unit j) Frame.unit := by
    dsimp only [β]
    rw [hu,hs]
  have ht (j : ℕ) : Flow.Room.UnitCharge F F.bound (F.puff j) (β (p,j)) := by
    rw [he]
    exact paid a hf c j
  let B := h.by_shell h₀ hE N.fine hσ (F.measurableSet_beyond N hq d)
    (F.diagram.pull β hβ) hb (Time.reachCost F N d) hC
  have hb₀ (j : ℕ) : |F.puff j| * (F.diagram.amp (β (p,j))*1) *
      Real.exp (max 0 (F.diagram.size (β (p,j))-0)) ≤ F.bound*1 := by
    rw [mul_one]
    exact ht j
  unfold Margin.exterior trace
  erw [Touch.Halo.slot_from_shells T u n h B
    ((Weight.one : Weight Q).pull Prod.fst measurable_fst) (F.flat o) rfl p i hb₀]
  refine integral_congr_ae (.of_forall fun j => ?_)
  dsimp only
  erw [flat T u o j,by_shell T u n h h₀ hE hσ (F.measurableSet_beyond N hq d)
    hβ hb (Time.reachCost F N d) hC p i (hs j) (he j) (hR j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
