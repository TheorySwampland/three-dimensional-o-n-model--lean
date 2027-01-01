module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Edges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Response

@[expose] public section
noncomputable section

/-! The shelter used by the motor is centered at the first item
when one exists. Its integer radius changes the cost by a constant. -/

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

open Flow.Motor (shelter)
open Network.Flow (breadth)

theorem log_breadth (F : Frame κ) (w : Family) :
    |log (breadth F.ratio.val w.2)| ≤ height F w := by
  have hh := height_root F w
  rcases (Flow.breadth_nonneg F.ratio.val w.2).eq_or_lt with he|hd
  · rw [← he,Real.log_zero,abs_zero]
    exact height_nonneg F w
  refine abs_le.mpr ⟨(Real.le_log_iff_exp_le hd).mpr ?_,(le_max_right _ _).trans hh⟩
  by_cases hw : w.1 = 0
  · have : IsEmpty (Fin w.1) := by rw [hw]; infer_instance
    exact False.elim (hd.not_ge (Flow.breadth_le le_rfl (fun i => isEmptyElim i)
      (fun i => isEmptyElim i)))
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  exact (low F w i).trans ((Item.first_le F.ratio_ge _).trans (Flow.last_le_breadth _ _ i))

def shelterCost (F : Frame κ) (N : Tuning κ) := ((N.margin:ℝ)+1) * log F.period

theorem shelterCost_nonneg (F : Frame κ) (N : Tuning κ) : 0 ≤ shelterCost F N :=
  mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) (Real.log_nonneg F.period_gt.le)

theorem shelter_fit (F : Frame κ) (N : Tuning κ) (w : Family) :
    Fits (shelterCost F N + height F w) (shelter F N w) := by
  let D := breadth F.ratio.val w.2
  change |log (F.period ^ (F.octave D + (N.margin:ℤ)))| ≤ _
  have hp := Real.log_nonneg F.period_gt.le
  have hv := octave_cost F 0 D
  rw [Nat.cast_zero,sub_zero,Nat.cast_zero,zero_add,one_mul] at hv
  rw [Real.log_zpow,Int.cast_add,Int.cast_natCast,abs_mul,abs_of_nonneg hp]
  have hz := mul_le_mul_of_nonneg_right (abs_add_le ((F.octave D):ℝ) (N.margin:ℝ)) hp
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N.margin)] at hz
  have hD : |log D| ≤ height F w := log_breadth F w
  unfold shelterCost
  linarith only [hv,hz,hD]

theorem shelter_bound (F : Frame κ) (N : Tuning κ) (w : Family) :
    extent F (w,shelter F N w) ≤ log 2 + shelterCost F N + height F w := by
  have hh : Enclosed F (height F w) (shelter F N w).1 w := by
    intro i
    let j : Fin w.1 := ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
    have hc : (shelter F N w).1 = (w.2 j).center :=
      congrArg Item.center (Flow.Room.slot_eq w j 0)
    rw [hc]
    exact ⟨(Flow.distance_le_breadth _ _ j i).trans (high F w),low F w i,
      (Flow.last_le_breadth _ _ i).trans (high F w)⟩
  have he := shelter_fit F N w
  exact (((hh.mono (le_add_of_nonneg_left (shelterCost_nonneg F N))).pad he).bound
    he.nonneg).trans_eq (add_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! One decomposition of the full response of a motor, valid on
all diagrams before normalization. -/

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

open Flow.Motor (shelter measurable_shelter loud)

set_option maxHeartbeats 1800000 in
def Located.response (h : Located δ M) :
    Timed F (discount F δ) (outlay F δ) M.response := by
  refine Timed.added (fun b : Bool => ?_)
  cases b with
  | false => exact h.edges.scale (loud F r) (fun _ => 1) measurable_const
  | true =>
    let f := fun p : Family × Fin r => ((p.1,shelter F N p.1),p.2)
    have hf : Measurable f :=
      (measurable_fst.prodMk (measurable_shelter.comp measurable_fst)).prodMk measurable_snd
    refine Timed.scale ?_ (loud F r) (fun _ => 1) measurable_const
    exact Timed.increase (R := extent F ∘ Prod.fst ∘ f) (H := height F ∘ Prod.fst)
      (h.answer.pull f hf) h.margin.pos.le ((measurable_extent F).comp (measurable_fst.comp hf))
      ((measurable_height F).comp measurable_fst)
      (log 2 + shelterCost F N) (fun p => shelter_bound F N p.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! A positive width gap pays simultaneously for the phase of
the insertion, all shells and the one size factor in the response. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

open Network.Flow (Family Tuning)
open Real (exp)
open scoped Ring

variable {κ : Type} {F : Frame κ} {r : ℕ} {α β : Wide} {δ : ℝ}

theorem budget_tone (h : Margin F δ) (t : F.Tone) (i : Fin r) :
    |outlay F δ (t.val.val,i)| ≤ exp ((δ * Tree.scope F) * F.size t) := by
  rw [outlay,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (height_tone t) h.pos.le

theorem interval (F : Frame κ) (h : α.val < β.val) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Margin F ε ∧ α.val + ε * Tree.scope F < β.val := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv := (ht.mul_const (Tree.scope F)).const_add α.val
  rw [zero_mul,add_zero] at hv
  exact (margin F).and (hv.eventually (gt_mem_nhds h))

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {N : Tuning κ} {o : F.Tables} {V : Family → ℝ}

def indexed (s : F.Solvable ι N r o V) (h : Margin F δ)
    (hu : α.val + δ * Tree.scope F < β.val) (x : Table.Map F.Tone) : Layers F.Tone r :=
  lower F r hu (measurable_outlay F δ) (budget_tone h)
    ((h.located s).response.map (F.put o α.width x))

set_option maxHeartbeats 1200000 in
theorem period_layers (s : F.Solvable ι N r o V) (h : Margin F δ)
    (hu : α.val + δ * Tree.scope F < β.val) :
    PeriodLayers s α β (discount F δ) (indexed s h hu) :=
  Timed.layers (s := s) (h.located s).response (measurable_outlay F δ) (budget_tone h)
    h.unit (mul_pos h.pos (Tree.scope_pos F)).le hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! The actual solved response and the integer correction now share
the same analytic family of normalized layers. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

open Network.Flow (Family Tuning)
open Real (exp)
open scoped Ring

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ}
    {α β γ : Wide} {θ δ : ℝ} {s : F.Solvable ι N r o V}

set_option maxHeartbeats 1200000 in
theorem corrected (s : F.Solvable ι N r o V) (data : s.PeriodData)
    (hu : α.val < β.val) (hv : β.val < γ.val) :
    ∃ δ, ∃ h : Margin F δ, ∃ ha : α.val + δ * Tree.scope F < β.val,
    ∃ θ ∈ Set.Ioo (discount F δ) 1,
    let Z := indexed s h ha
    let E := F.widen α.val β.val
    let L := F.widen β.val γ.val
    let B := (s.equationAt β).period ∘ E
    let A := s.flow β.val γ.val ∘ E
    let row := phaseEntry F.Tone r (discount F δ)
    PeriodLayers s α β (discount F δ) Z ∧
    PeriodRows θ (F.slice o α.width) L Table.eval B A
      (fun v => total_field θ L row (Z v) (B v) (A v))
      (fun v => collect θ row (Z v)) := by
  obtain ⟨δ,h,ha⟩ := (interval F hu).exists
  obtain ⟨θ,ht,hθ⟩ := exists_between h.unit.2
  have hp := period_layers (α := α) (β := β) s h ha
  exact ⟨δ,h,ha,θ,⟨ht,hθ⟩,hp,hp.physical_rows data hv ht hθ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
