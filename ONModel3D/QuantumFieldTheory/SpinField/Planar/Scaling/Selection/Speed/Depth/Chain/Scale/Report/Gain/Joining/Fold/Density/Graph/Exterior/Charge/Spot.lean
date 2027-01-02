module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Kernel

/-! Match one shell of the timed symbol to the bounded point operator. The identity also covers a shell carrying neither a template nor a marked sphere. -/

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
open Real (log)

variable {N : Tuning κ} {c : Option (Fin F.ends.count)} {j : ℕ}
    {b : Q → ℝ} {σ β : Q × ℕ → Flow.Family} {U : Set ((Q × ℕ) × Point 2)}

omit [MeasurableSpace Q] in
theorem kernel_at (p : Q) (i : Fin r)
    (hs : σ (p,j) = scene F c Frame.unit j)
    (hR : ∀ y, (((p,j),y) ∈ U) ↔ y ∈ region F N c j) (y : Point 2) :
    Flow.fairKernel volume (F.grain N.fine σ U) (fun _ => 1) F.bound (((p,j),i),y) =
      kernel F N c j ((),y) := by
  have he (v : Point 2) : F.grain N.fine σ U (((p,j),i),v) = grain F N c j ((),v) := by
    by_cases hv : v ∈ region F N c j
    · rw [Frame.grain,grain,Set.indicator_of_mem ((hR v).mpr hv),Set.indicator_of_mem hv]
      dsimp only
      rw [hs]
      rfl
    rw [Frame.grain,grain,Set.indicator_of_notMem (mt (hR v).mp hv),
      Set.indicator_of_notMem hv]
  have ht : Flow.Fair volume (F.grain N.fine σ U) (fun _ => 1) F.bound ((p,j),i) ↔
      Flow.Fair volume (grain F N c j) (fun _ => 1) F.bound () := by
    simp only [Flow.Fair,he]
  rw [kernel,Flow.fairKernel,Flow.fairKernel]
  by_cases h : Flow.Fair volume (grain F N c j) (fun _ => 1) F.bound ()
  · rw [ite_eq_left (ht.mpr h),ite_eq_left h,he]
  rw [ite_eq_right (mt ht.mp h),ite_eq_right h]

theorem keep_at (hσ : Measurable σ) (hβ : Measurable β) (p : Q) (i : Fin r)
    (hs : σ (p,j) = scene F c Frame.unit j)
    (he : β (p,j) = Flow.pad (scene F c Frame.unit j) Frame.unit) (y : Point 2) :
    Weight.trim ((F.placed r).pull (F.spot N.fine σ) (F.measurable_place N.fine hσ))
      (((F.diagram.pull β hβ).pull Prod.fst measurable_fst).pull Prod.fst measurable_fst)
      (fun _ => 1) F.bound (((p,j),i),y) = keep F N c j y := by
  change (if Flow.Room.Charge F F.bound 1
    (Flow.pad (σ (p,j)) (F.around N.fine (σ (p,j)) y)) (β (p,j)) then (1:ℝ) else 0) = _
  rw [hs,he]
  rfl

theorem by_shell (h : Margin F δ) (h₀ : Placed (Time.discount F δ) E)
    (hE : E.weight = F.placed r) (hσ : Measurable σ) (hU : MeasurableSet U)
    (hβ : Measurable β) (hb : Measurable b) (C : ℝ)
    (hC : ∀ p y, (p,y) ∈ U →
      |log (Flow.clearance (σ p) y)| ≤ C+b p.1+p.2*log F.ratio.val)
    (p : Q) (i : Fin r) (hs : σ (p,j) = scene F c Frame.unit j)
    (he : β (p,j) = Flow.pad (scene F c Frame.unit j) Frame.unit)
    (hR : ∀ y, (((p,j),y) ∈ U) ↔ y ∈ region F N c j) :
    Touch.Halo.slot (h.by_shell h₀ hE N.fine hσ hU (F.diagram.pull β hβ) hb C hC) T u n ((p,j),i) =
      ∫ y, kernel F N c j ((),y) * (keep F N c j y *
        Touch.Halo.slot h₀ T u n ((hull F N c j y).1,(hull F N c j y).2,i)) := by
  unfold Margin.by_shell
  erw [dense T u n]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [kernel_at p i hs hR y,keep_at hσ hβ p i hs he y,Frame.spot]
  dsimp only
  rw [hs]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
