module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Tally
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region

/-! The insertion and the remaining diagram need not have the same weight. Use the original region certificate to pay for the transfer, including the direction left on an exterior boundary. -/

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

open Time (Placed discount levy)
open Flow.Room (Region)
open Real (log exp)
open QFTInfra.Foundation (Point)

variable {δ : ℝ} {r : ℕ} {E : F.Quantity o (Frame.Place r)}
    {b : Q → ℝ} {σ β : Q × ℕ → Flow.Family} {U : Set ((Q × ℕ) × Point 2)}
    (T : F.Tables) (u : Wide) (n : ℤ)

theorem slot_by_shell (h : Margin F δ) (h₀ : Placed (Time.discount F δ) E)
    (hE : E.weight = F.placed r) (N : Tuning κ) (hσ : Measurable σ) (hU : MeasurableSet U)
    (hβ : Measurable β) (hb : Measurable b) (C : ℝ)
    (hC : ∀ p y, (p,y) ∈ U →
      |log (Flow.clearance (σ p) y)| ≤ C+b p.1+p.2*log F.ratio.val)
    (p : Q × ℕ) (i : Fin r)
    (hr : Region F N F.bound (σ p) (β p) {y | (p,y) ∈ U} 1) (hw : (σ p).1 ≠ 0) :
    slot (h.by_shell h₀ hE N.fine hσ hU (F.diagram.pull β hβ) hb C hC) T u n (p,i) =
      ∫ y, F.grain N.fine σ U ((p,i),y) * slot h₀ T u n (F.spot N.fine σ ((p,i),y)) := by
  unfold Margin.by_shell
  apply slot_denseAt
  · refine le_trans (lintegral_mono fun y => ?_) (hr.mass hw)
    by_cases hy : (p,y) ∈ U
    · simp only [Frame.grain,Set.indicator_of_mem hy,
        Set.indicator_of_mem (show y ∈ {x | (p,x) ∈ U} from hy),le_refl]
    simp only [Frame.grain,Set.indicator_of_notMem hy,
      Set.indicator_of_notMem (show y ∉ {x | (p,x) ∈ U} from hy),le_refl]
  exact hr.price hw

theorem slot_from_shells (h : Margin F δ) {Y : F.Quantity o ((Q × ℕ) × Fin r)}
    (hy : Timed F (Time.discount F δ) (levy δ b) Y)
    (c : Flow.Weight (Q × Fin r)) (G : F.Quantity o ℕ) (hG : G.weight = Flow.Weight.one)
    (p : Q) (i : Fin r) (hp : ∀ j : ℕ,
      |F.puff j| * Y.weight.amp ((p,j),i) *
        exp (max 0 (Y.weight.size ((p,j),i) - c.size (p,i))) ≤ F.bound * c.amp (p,i)) :
    slot (h.from_shells hy c G hG) T u n (p,i) =
      ∫ j : ℕ, (1/2:ℝ)^j * (F.puff j * slot hy T u n ((p,j),i) * G.map T (u,j))
        ∂Measure.count := by
  let f := fun p : (Q × Fin r) × ℕ => ((p.1.1,p.2),p.1.2)
  have hf : Measurable f :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have ha : ∀ j, Flow.Weight.Pays (Y.pull f hf).weight (c.pull Prod.fst measurable_fst)
      (fun z => F.puff z.2) F.bound ((p,i),j) := hp
  unfold Margin.from_shells
  erw [slot_tally_paid T u n (b := Time.tax δ b) (hy.pull f hf) h.unit c G hG (p,i) ha]
  refine integral_congr_ae (.of_forall fun j => ?_)
  dsimp only
  erw [slot_pull T u n hy f hf ((p,i),j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
