module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Refine

/-! The gain is stable under integrating a density against a moving region, and under summing over additional chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set
open Flow.Frame (Place)
open QFTInfra.Foundation (Point)

variable {κ P Q : Type} [MeasurableSpace P] [MeasurableSpace Q] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {r : ℕ} {N : Tuning κ}

theorem Lift.lower_under {S : F.Quantity o P} {σ τ : P → Family}
    (h : t.Lift S (fun p => amount F.ratio.val (σ p))) (hσ : Measurable σ)
    (hτ : Measurable τ) {E : Set P}
    (he : ∀ p ∈ E, amount F.ratio.val (τ p) ≤ amount F.ratio.val (σ p)) :
    t.Lift S (fun p => amount F.ratio.val (τ p)) E :=
  (h.on (subset_univ E)).lower ((measurable_amount _).comp hσ)
    ((measurable_amount _).comp hτ) he

theorem Lift.denseAt {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (hw : X.weight = F.placed r) (m : ℕ) (σ : Q → Family) (hσ : Measurable σ)
    (Z : Set (Q × Point 2)) (hZ : MeasurableSet Z) (A : Q → ℝ)
    (hA : Measurable A) (hA' : ∀ q, 0 < A q) (c : Weight Q) :
    t.Lift (F.denseAt X hw m σ hσ Z hZ A hA hA' c) (fun p => amount F.ratio.val (σ p.1)) := by
  unfold Frame.denseAt
  refine Lift.average (E := univ) ?_ _ _ _ _ _ _ _ (fun _ _ _ _ => trivial)
  exact (hx.pull_all _ _).scale _ _

theorem Lift.dense {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (hw : X.weight = F.placed r) (m : ℕ) (σ : Q → Family) (hσ : Measurable σ)
    (Z : Set (Q × Point 2)) (hZ : MeasurableSet Z) (A : Q → ℝ)
    (hA : Measurable A) (hA' : ∀ q, 0 < A q) :
    t.Lift (F.dense X hw m σ hσ Z hZ A hA hA') (fun p => amount F.ratio.val (σ p.1)) :=
  hx.denseAt hw m σ hσ Z hZ A hA hA' _

theorem Lift.shell {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (hw : X.weight = F.placed r) (m : ℕ) (σ : Q × ℕ → Family) (hσ : Measurable σ)
    (Z : Set ((Q × ℕ) × Point 2)) (hZ : MeasurableSet Z)
    (τ : Q → Family) (hτ : Measurable τ)
    (he : ∀ p, amount F.ratio.val (τ p.1) ≤ amount F.ratio.val (σ p)) :
    t.Lift (F.dense X hw m σ hσ Z hZ (fun _ => 1) measurable_const (fun _ => one_pos))
      (fun p => amount F.ratio.val (τ p.1.1)) :=
  (hx.dense hw m σ hσ Z hZ _ _ _).lower_under (hσ.comp measurable_fst)
    (hτ.comp (measurable_fst.comp measurable_fst)) (fun p _ => he p.1)

theorem Lift.halo {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (hw : X.weight = F.placed r) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    t.Lift (F.halo N X hw G hG) (fun p => amount F.ratio.val p.1.1) := by
  unfold Frame.halo
  refine Lift.tally ?_ _ _ _
  have hh := hx.shell hw N.fine (F.husk N) (F.measurable_husk N) (F.shells N)
    (F.measurableSet_shells N) Prod.fst measurable_fst (fun p => by unfold Frame.husk; exact join_left _ _ _)
  exact hh.pull_all _ _

theorem Lift.exterior {X : F.Quantity o (Place r)} (hx : t.Lift X (atPlace F))
    (hw : X.weight = F.placed r) (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    t.Lift (F.exterior N X hw G hG Frame.wrap Frame.measurable_wrap Prod.snd measurable_snd 0 F.hulled)
      (fun p => amount F.ratio.val p.1.1) := by
  unfold Frame.exterior
  refine Lift.tally ?_ _ _ _
  have hh := (hx.denseAt hw N.fine Frame.wrap Frame.measurable_wrap (F.beyond N Prod.snd 0)
    (F.measurableSet_beyond N measurable_snd 0) (fun _ => 1) measurable_const
      (fun _ => one_pos) (F.diagram.pull (fun p => pad (Frame.wrap p) p.1.2)
        (measurable_pad.comp (Frame.measurable_wrap.prodMk
          (measurable_snd.comp measurable_fst))))).lower_under (E := Set.univ)
      (Frame.measurable_wrap.comp measurable_fst)
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (fun p _ => join_left _ _ _)
  exact hh.pull_all _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
