module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Edge

@[expose] public section
noncomputable section

/-! Read the side opposite to a cut. A cap adds only a fixed
constant to the cost of the position of the new point. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere Hulled Tuning pad)
open Flow.Room (Before Below)
open Flow.Motor (Site' seam half)
open Real (exp log)
open QFTInfra.Foundation (Point radius)

variable {R L : ℝ} {x : Point 2} {w v : Family} {q : Sphere} {r : ℕ}

open Flow.Motor (word capped tip hull opposite)
open Network.Flow (root clearance)

theorem tip_present (F : Frame κ) (b : Bool) (i : Fin F.ends.count) (p : Hulled)
    (j : Fin (word F b i).size) :
    ∃ a : Fin (capped F b i p).1, (capped F b i p).2 a = tip F b i j p := by
  refine ⟨Fin.natAdd p.1.1 j,?_⟩
  simp only [capped,Flow.join,Flow.Pattern.at,Fin.append_right,tip]

theorem tip_bound (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count)
    (p : Hulled) (j : Fin (word F b i).size) :
    rootHeight F (root (capped F b i p) (tip F b i j p)) ≤
      log 2 + capCost F N b i + extent F p := by
  obtain ⟨a,ha⟩ := tip_present F b i p j
  rw [← ha]
  refine (height_mono ((root_below F _ a).trans
    (Flow.Room.old_pad _ (hull F N p.2) F.ratio.val))).trans ?_
  exact hull_bound F N b i p

def boundaryCost (F : Frame κ) (N : Tuning κ) (b : Bool) (i : Fin F.ends.count) :=
  log 2 + log (F.period ^ N.hollow) + capCost F N b i

theorem opposite_radius {p : Hulled} {N : Tuning κ} {b : Bool} {i : Fin F.ends.count}
    {y : Point 2} (h : (p,y) ∈ opposite F N b i) :
    |log (clearance (capped F b i p) y)| ≤ boundaryCost F N b i + extent F p := by
  let R := capCost F N b i + extent F p
  let U := log (F.period^N.hollow)
  have hu : 0 ≤ U := Real.log_nonneg (one_le_pow₀ F.period_gt.le)
  have hr : R ≤ R + U := le_add_of_nonneg_right hu
  have hh := cap_fits F N b i p
  have hw := (cap_box F N b i p).boxed.mono hr
  have hy : radius (y-p.2.1) ≤ exp (R + U) := by
    have hp := h.1
    split at hp
    · rw [Real.exp_add,show exp U = F.period^N.hollow from Real.exp_log (pow_pos F.period_pos _)]
      exact hp.2.le.trans (mul_le_mul_of_nonneg_right hh.bounds.2 (pow_pos F.period_pos _).le)
    · exact hp.le.trans (((fits_pad F p.1 p.2).mono
        ((le_add_of_nonneg_left (capCost_nonneg F N b i)).trans hr)).bounds.2)
  refine (hw.distance (hh.nonneg.trans hr) hy).trans_eq ?_
  unfold boundaryCost
  change log 2 + (capCost F N b i + extent F p + U) =
    log 2 + U + capCost F N b i + extent F p
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Absorb any fixed additive expense in the operator norm while
retaining the full variable price of the observed diagram. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {a b : P → ℝ} {S Y : F.Quantity o P}

open Real (exp log)

variable {R H : P → ℝ} {δ : ℝ}

def Timed.increase (h : Timed F τ (fun p => exp (δ * R p)) S)
    (hδ : 0 ≤ δ) (hR : Measurable R) (hH : Measurable H)
    (C : ℝ) (hc : ∀ p, R p ≤ C + H p) :
    Timed F τ (fun p => exp (δ * H p)) S := by
  refine h.reprice (Real.measurable_exp.comp (measurable_const.mul hR))
    (Real.measurable_exp.comp (measurable_const.mul hH)) (fun _ => Real.exp_pos _)
    (Real.exp_pos (δ * C)).le ?_
  intro p
  rw [abs_of_pos (Real.exp_pos _),← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc p) hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The bulk integral on the opposite side retains its original
phase. The point responses are read at the actual template units. -/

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

open Flow.Motor (word capped tip hull opposite measurable_capped measurable_tip
  measurableSet_opposite shut)
variable {b : Bool} {i : Fin F.ends.count}

set_option maxHeartbeats 1600000 in
def Located.opposite (h : Located δ M) (b : Bool) (i : Fin F.ends.count) :
    Timed F (discount F δ) (tax δ (extent F)) (M.sideTerm b i none) := by
  refine Timed.scale ?_ (F.hulledRow r) (fun _ => 1) measurable_const
  refine h.cell.denseAt h.margin.unit M.density_weight N.fine (measurable_capped _ _)
    (measurableSet_opposite _ _) (fun _ => 1) measurable_const (fun _ => one_pos)
    F.hulled (measurable_phase_cost _ _ _) (measurable_tax (measurable_extent F))
    (fun _ => Real.exp_pos _)
    (Real.exp_pos (δ * (boundaryCost F N b i + (N.fine+1) * Real.log F.period))).le ?_
  intro p y hy
  have hh := h.margin.spot_cost N.fine (capped F b i) p (n := 0)
    (C := boundaryCost F N b i) (R := extent F p.1) (y := y) (by
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact opposite_radius hy)
  rw [pow_zero,mul_one] at hh
  exact hh

set_option maxHeartbeats 1600000 in
def Located.tip (h : Located δ M) (b : Bool) (i : Fin F.ends.count) (j : Fin (word F b i).size) :
    Timed F (discount F δ) (tax δ (extent F)) (M.sideTerm b i (some (some (some j)))) := by
  let f := fun p : Hulled × Fin r => (Flow.root (capped F b i p.1) (Flow.Motor.tip F b i j p.1),p.2)
  have hf : Measurable f :=
    (Flow.measurable_root.comp (((measurable_capped b i).comp measurable_fst).prodMk
      ((measurable_tip b i j).comp measurable_fst))).prodMk measurable_snd
  have ht := h.touch.pull f hf
  refine Timed.scale ?_ (F.hulledRow r) (fun _ => 1) measurable_const
  exact Timed.increase (R := rootHeight F ∘ Prod.fst ∘ f)
    (H := extent F ∘ Prod.fst) ht h.margin.pos.le
    ((measurable_rootHeight F).comp (measurable_fst.comp hf))
    ((measurable_extent F).comp measurable_fst) (Real.log 2 + capCost F N b i)
    (fun p => tip_bound F N b i p.1 j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Keep the normalization of the template points and the entire
far contribution before recombining the terms of a cut. -/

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

open Flow.Motor (word capped tip hull opposite measurable_capped measurable_tip
  measurableSet_opposite shut)
variable {b : Bool} {i : Fin F.ends.count}

set_option maxHeartbeats 1500000 in
def Located.cap_units (h : Located δ M) :
    Timed F (discount F δ) (tax δ (extent F))
      (M.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd) := by
  let C := |Real.log F.ends.unit.val|
  let R := fun p : Hulled × Fin r => C + extent F p.1
  have hm : Measurable R :=
    measurable_const.add ((measurable_extent F).comp measurable_fst)
  have ht := h.drift.pull (Prod.snd : Hulled × Fin r → Fin r) measurable_snd
  have hf := Flat.onSphere ht h.margin (R := R) (q := fun p => Flow.resize F.ends.unit p.1.2)
    ((Flow.measurable_resize _).comp (measurable_snd.comp measurable_fst)) hm
    (fun p => (fits_pad F p.1.1 p.1.2).resize _)
  exact Timed.increase (H := extent F ∘ Prod.fst) hf h.margin.pos.le hm
    ((measurable_extent F).comp measurable_fst) C (fun _ => le_rfl)

set_option maxHeartbeats 1600000 in
def Located.side_away (h : Located δ M) (b : Bool) (i : Fin F.ends.count) :
    Timed F (discount F δ) (tax δ (extent F)) (M.sideTerm b i (some (some none))) := by
  let f := fun p : Hulled × Fin r => ((capped F b i p.1,hull F N p.1.2),p.2)
  have hf : Measurable f := (((measurable_capped b i).comp measurable_fst).prodMk
    ((Flow.measurable_resize _).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have ht := h.away.pull f hf
  refine Timed.scale ?_ (F.hulledRow r) (fun _ => if b then 1 else 0) measurable_const
  exact Timed.increase (R := extent F ∘ Prod.fst ∘ f)
    (H := extent F ∘ Prod.fst) ht h.margin.pos.le
    ((measurable_extent F).comp (measurable_fst.comp hf))
    ((measurable_extent F).comp measurable_fst) (Real.log 2 + capCost F N b i)
    (fun p => hull_bound F N b i p.1)

set_option maxHeartbeats 1400000 in
def Located.side (h : Located δ M) (b : Bool) (i : Fin F.ends.count) :
    Timed F (discount F δ) (tax δ (extent F)) (M.side b i) := by
  refine Timed.added ?_
  rintro (_ | _ | _ | j)
  · exact h.opposite b i
  · exact (h.cap_units.left_weigh
      ((shut o b i).pull (Prod.fst : Hulled × Fin r → Hulled) measurable_fst) rfl).scale
        (F.hulledRow r) (fun _ => -((word F b i).size : ℝ)) measurable_const
  · exact h.side_away b i
  · exact h.tip b i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
