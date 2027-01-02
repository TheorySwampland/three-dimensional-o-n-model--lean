module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions

/-! Read all opening masks at one reference color. Their actual magnitudes include both the fixed truncation and the change of diagram weight at the chosen width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network MeasureTheory
open Network.Flow (Frame Wide Hulled Sphere Tuning Weight)
open Flow.Room (tag)
open scoped Classical

variable {κ : Type} {F : Frame κ} {p : Hulled} {α : Wide}

def count (F : Frame κ) (p : Hulled) := F.touched (tag p)

def altered (F : Frame κ) (m : ℕ) (p : Hulled) : Hulled :=
  ((F.yielded m (tag p)).1,p.2)

abbrev Pair (F : Frame κ) := Fin F.ends.count × Fin F.ends.count
abbrev Choice (F : Frame κ) := Option (Option (Pair F × Bool))

def retained (q : Pair F) (b : Bool) := cond b q.1 q.2

def detached (q : Pair F) (b : Bool) := cond b q.2 q.1

def separate (F : Frame κ) (q : Pair F) (b : Bool) (p : Hulled) : Hulled :=
  (F.closed (retained q b) b (tag p),p.2)

def opposite (F : Frame κ) (q : Pair F) (b : Bool) (p : Hulled) :=
  F.closed (detached q b) (!b) (tag p)

def dropped (F : Frame κ) (p : Hulled) : Hulled :=
  ((F.dropped (tag p)).1,p.2)

theorem tag_measurable : Measurable tag :=
  measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

theorem measurable_separate (F : Frame κ) (q : Pair F) (b : Bool) :
    Measurable (separate F q b) :=
  ((F.measurable_closed _ b).comp tag_measurable).prodMk measurable_snd

theorem measurable_opposite (F : Frame κ) (q : Pair F) (b : Bool) :
    Measurable (opposite F q b) :=
  (F.measurable_closed _ (!b)).comp tag_measurable

theorem measurable_dropped (F : Frame κ) : Measurable (dropped F) :=
  (measurable_fst.comp (F.measurable_dropped.comp tag_measurable)).prodMk measurable_snd

def input (F : Frame κ) : Choice F → Weight (Frame.Place 1)
  | none => F.placed 1
  | some none => (F.placed 1).pull F.dropped F.measurable_dropped
  | some (some (q,b)) =>
    ((F.placed 1).pull (fun p => (F.closed (retained q b) b p,p.2))
      ((F.measurable_closed _ b).prodMk measurable_snd)).mul
        (F.diagram.pull (F.closed (detached q b) (!b)) (F.measurable_closed _ _))

def zone (F : Frame κ) (b : Bool) : Set (Frame.Place 1) :=
  F.blocked ∩ cond b F.interior F.interiorᶜ

theorem measurable_zone (F : Frame κ) (b : Bool) : MeasurableSet (zone F b) :=
  F.measurableSet_blocked.inter (by
    cases b
    · exact F.measurableSet_interior.compl
    · exact F.measurableSet_interior)

def sign (F : Frame κ) : Choice F → Frame.Place 1 → ℝ
  | none => F.blockedᶜ.indicator 1
  | some none => F.blocked.indicator 1
  | some (some (_,b)) => (zone F b).indicator (-1)

theorem measurable_sign (F : Frame κ) (c : Choice F) : Measurable (sign F c) := by
  rcases c with _ | (_ | ⟨q,b⟩)
  · exact measurable_one.indicator F.measurableSet_blocked.compl
  · exact measurable_one.indicator F.measurableSet_blocked
  exact measurable_one.neg.indicator (measurable_zone F b)

def mask (F : Frame κ) (α : Wide) (a : Weight (Frame.Place 1))
    (m : Frame.Place 1 → ℝ) (p : Hulled) :=
  Weight.trim a (F.placed 1) m F.bound (tag p) *
    (a.level α (tag p) / (F.placed 1).level α (tag p))

theorem measurable_mask (F : Frame κ) (α : Wide) (a : Weight (Frame.Place 1))
    {m : Frame.Place 1 → ℝ} (hm : Measurable m) : Measurable (mask F α a m) :=
  ((Weight.measurable_trim _ _ hm _).mul
    ((a.measurable_level.div (F.placed 1).measurable_level).comp
      (measurable_const.prodMk measurable_id))).comp tag_measurable

theorem mask_le (F : Frame κ) (α : Wide) (a : Weight (Frame.Place 1))
    (m : Frame.Place 1 → ℝ) (p : Hulled) :
    |mask F α a m p| ≤ F.bound :=
  Weight.trim_level _ _ _ F.bound_nonneg _ _

theorem mask_support {a : Weight (Frame.Place 1)} {m : Frame.Place 1 → ℝ}
    (h : mask F α a m p ≠ 0) : m (tag p) ≠ 0 := by
  intro he
  apply h
  rw [mask,Weight.trim,he,ite_self,zero_mul]

def factor (F : Frame κ) (α : Wide) (c : Choice F) :=
  mask F α (input F c) (sign F c)

theorem measurable_factor (F : Frame κ) (α : Wide) (c : Choice F) :
    Measurable (factor F α c) :=
  measurable_mask F α _ (measurable_sign F c)

theorem factor_le (F : Frame κ) (α : Wide) (c : Choice F) (p : Hulled) :
    |factor F α c p| ≤ F.bound :=
  mask_le _ _ _ _ _

theorem none_support (h : factor F α none p ≠ 0) : tag p ∉ F.blocked :=
  Set.mem_of_indicator_ne_zero (mask_support h)

theorem drop_support (h : factor F α (some none) p ≠ 0) : tag p ∈ F.blocked :=
  Set.mem_of_indicator_ne_zero (mask_support h)

theorem split_support {q : Pair F} {b : Bool}
    (h : factor F α (some (some (q,b))) p ≠ 0) : tag p ∈ zone F b :=
  Set.mem_of_indicator_ne_zero (mask_support h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
