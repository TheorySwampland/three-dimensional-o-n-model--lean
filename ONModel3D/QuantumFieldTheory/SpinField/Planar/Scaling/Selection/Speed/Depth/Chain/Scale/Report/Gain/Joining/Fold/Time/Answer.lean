module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Answer

@[expose] public section
noncomputable section

/-! The normalization is computed once at the standard two-point
diagram. The fixed finite change of unit retains its integer steps. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Rooted Hulled Weight Motor Tuning Sphere)
open QFTInfra.Foundation (Point radius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {δ : ℝ} {N : Tuning κ} {M : Motor F N r o}

open Flow.Motor (standard)

set_option maxHeartbeats 1200000 in
def Located.drift (h : Located δ M) : Flat (discount F δ) M.drift := by
  refine Timed.added (fun i : Bool => ?_)
  cases i with
  | false =>
    have hg : Flat (discount F δ)
        (M.near.pull (fun l : Fin r => (.inr 0,(0,l))) .of_discrete) :=
      h.close.pull (fun l : Fin r => (.inr 0,(0,l))) .of_discrete
    exact (hg.steps h.margin.unit N.apart).times
      (Symbol.constant (fun _ : Fin r => -(N.apart/F.long : ℝ)) measurable_const
        fun _ => le_rfl) (Symbol.pull_one M.near_weight _ _) rfl
  | true =>
    have ht := (h.raw.pull (fun l : Fin r => (standard F N,l)) .of_discrete).finite
    exact (ht.scale Weight.one (fun _ => 1/2) measurable_const).times
      ((M.link.pull (fun _ => ()) measurable_const).times (M.link.pull (fun _ => ()) measurable_const)
        (Symbol.pull_one M.link_weight _ _) (Symbol.pull_one M.link_weight _ _)) rfl rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Attach the normalization to the actual point units. The final
coefficient is exactly the number of magnetic points, with its sign. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Rooted Hulled Weight Motor Tuning Sphere)
open QFTInfra.Foundation (Point radius)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {δ : ℝ} {N : Tuning κ} {M : Motor F N r o}

open Network.Flow (pointCount measurable_pointCount)
open Flow.Motor (heavy)

def pointTotal (p : Hulled × Fin r) : ℕ := max 1 (pointCount p.1.1)

theorem measurable_pointTotal : Measurable (pointTotal (r := r)) :=
  measurable_const.max (measurable_pointCount.comp (measurable_fst.comp measurable_fst))

set_option maxHeartbeats 1200000 in
def Located.units (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F))
      (M.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd) := by
  have hv := h.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd
  refine Flat.references (P := Hulled × Fin r) hv h.margin (measurable_pointTotal (r := r))
    (fun _ => Nat.zero_lt_one.trans_le (le_max_left _ _))
    (q := fun p : (Hulled × Fin r) × ℕ => reference p.1.1.1 p.2)
    (R := fun p : Hulled × Fin r => extent F p.1) ?_ ((measurable_extent F).comp measurable_fst)
    (fun p => fits_reference F p.1.1 p.2)
  exact measurable_reference.comp
    (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)

set_option maxHeartbeats 1200000 in
def Located.answer (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F)) M.answer := by
  refine Timed.added (fun i : Bool => ?_)
  cases i with
  | true => exact h.raw
  | false =>
    exact (h.units.left_weigh ((F.read o Prod.fst measurable_fst).pull
      (Prod.fst : Hulled × Fin r → Hulled) measurable_fst) rfl).scale (heavy F r)
      (fun p => -(pointCount p.1.1 : ℝ))
      (((measurable_from_nat (f := fun n : ℕ => (n:ℝ))).comp
        (measurable_pointCount.comp (measurable_fst.comp measurable_fst))).neg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
