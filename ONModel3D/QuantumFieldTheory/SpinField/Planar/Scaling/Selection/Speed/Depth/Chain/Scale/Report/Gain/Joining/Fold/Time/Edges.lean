module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Side

@[expose] public section
noncomputable section

/-! The derivative of the matrix inverse is a product with only
one marked factor. Time that factor before moving it to a cut. -/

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

open Flow.Motor (Site' seam half measurable_half measurable_halfRow measurable_seam
  shut plain facing)
open Real (exp log)

abbrev Pair (F : Frame κ) := Fin F.ends.count × Fin F.ends.count

def Located.pairing (h : Located δ M) : Flat (discount F δ) M.pairingRow :=
  (h.answer.pull (fun q : Pair F × Fin r => (facing F N q.1,q.2)) .of_discrete).finite.scale
    Weight.one (fun _ => 1) measurable_const

set_option maxHeartbeats 1400000 in
def Located.link (h : Located δ M) : Flat (discount F δ) M.linkRow := by
  refine Timed.added (fun i : Pair F => ?_)
  have hp := h.pairing.pull (fun q : Pair F × Fin r => (i,q.2)) .of_discrete
  exact hp.left_times
    ((M.link'.pull (fun q : Pair F × Fin r => (i.1,q.1.2)) .of_discrete).times
      (M.link'.pull (fun q => (q.1.1,i.2)) .of_discrete) rfl rfl) rfl rfl

def jointHeight (F : Frame κ) (s : Site' r) :=
  max (extent F (half F true s)) (extent F (half F false s))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem measurable_jointHeight (F : Frame κ) :
    Measurable (jointHeight (r := r) F) :=
  ((measurable_extent F).comp (measurable_half true)).max
    ((measurable_extent F).comp (measurable_half false))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem jointHeight_le (F : Frame κ) {s : Site' r} (h : Flow.IsMark s.1.1 s.2) :
    jointHeight F s ≤ height F s.1.1 :=
  max_le (half_cost F true h) (half_cost F false h)

def Located.at_seam (h : Located δ M) (i : Pair F) :
    Timed F (discount F δ) (fun s => exp (δ * jointHeight F s))
      (M.linkRow.pull (fun s : Site' r => (i,s.1.2))
        (measurable_const.prodMk (measurable_snd.comp measurable_fst))) := by
  have hl := h.link.pull (fun s : Site' r => (i,s.1.2))
    (measurable_const.prodMk (measurable_snd.comp measurable_fst))
  refine Flat.onSphere hl h.margin (q := seam F) measurable_seam (measurable_jointHeight F) ?_
  intro p
  exact (fits_pad F (half F true p).1 (half F true p).2).mono (le_max_left _ _)

def Located.on_half (h : Located δ M) (b : Bool) (i : Fin F.ends.count) :
    Timed F (discount F δ) (fun s => exp (δ * jointHeight F s))
      ((M.side b i).pull (fun s : Site' r => (half F b s,s.1.2)) (measurable_halfRow b)) := by
  refine Timed.increase (R := extent F ∘ half F b)
    ((h.side b i).pull _ (measurable_halfRow b)) h.margin.pos.le
      ((measurable_extent F).comp (measurable_half b)) (measurable_jointHeight F) 0 ?_
  intro p
  rw [zero_add]
  cases b with
  | true => exact le_max_left _ _
  | false => exact le_max_right _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! Recombine the derivative on both sides of the cutting sphere
and the inverse matrix. Only actual marks enter the final average. -/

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

open Flow.Motor (Site' seam half measurable_half measurable_halfRow measurable_seam
  shut plain facing)
open Real (exp log)

open Flow.Motor (measurable_seams seams)

set_option maxHeartbeats 1800000 in
def Located.edge (h : Located δ M) (i : Pair F × Fin 3) :
    Timed F (discount F δ) (fun s => exp (δ * jointHeight F s)) (M.edgeTerm i) := by
  obtain ⟨i,j⟩ := i
  let c := (plain F r).pull (Prod.fst : Site' r → Family × Fin r) measurable_fst
  let U := (shut o true i.1).pull (half (r := r) F true) (measurable_half _)
  let V := (shut o false i.2).pull (half (r := r) F false) (measurable_half _)
  let D := M.link'.pull (fun _ : Site' r => i) measurable_const
  match j with
  | 0 => exact (((h.on_half false i.2).left_mul U).weigh D rfl).scale c (fun _ => -1) measurable_const
  | 1 => exact (((h.on_half true i.1).left_mul V).weigh D rfl).scale c (fun _ => -1) measurable_const
  | 2 => exact ((h.at_seam i).left_weigh (U.mul V) rfl).scale c (fun _ => 1) measurable_const

def outlay (F : Frame κ) (δ : ℝ) (p : Family × Fin r) := exp (δ * height F p.1)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem measurable_outlay (F : Frame κ) (δ : ℝ) : Measurable (outlay (r := r) F δ) :=
  measurable_tax (measurable_height F)

set_option maxHeartbeats 1800000 in
def Located.edges (h : Located δ M) :
    Timed F (discount F δ) (outlay F δ) M.edges := by
  have hs := Timed.added (hc := M.edgeTerm_weight) h.edge
  refine hs.average_on h.margin.unit rfl measurable_seams
    ((Flow.measurable_size F.ratio.val).comp measurable_fst)
    (fun p => Flow.size_pos _ p.1) zero_le_one
    (Real.measurable_exp.comp (measurable_const.mul (measurable_jointHeight F)))
    (measurable_outlay F δ) (fun _ => Real.exp_pos _) zero_le_one ?_
  intro p n hn
  have hm : Flow.IsMark p.1 n := by
    by_contra hn'
    exact hn (ite_eq_right hn')
  change |exp (δ * jointHeight F (p,n))| ≤ 1 * exp (δ * height F p.1)
  rw [abs_of_pos (Real.exp_pos _),one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (jointHeight_le F (s := (p,n)) hm) h.margin.pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
