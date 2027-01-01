module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the fixed cutoff each refinement charges only its own scale ratio. No extra diameter term is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

open Finset
open Real (log)

theorem edit_before (B : ℝ) (t : Spacing) (V : Finset (Fin w.1)) (ha : (w.2 a).marks = 0) :
    Below B (edit w t (insert a V)) (pad (edit w t V) (Room.site (w.2 a) t)) := by
  intro (i : Fin w.1)
  by_cases hi : i = a
  · subst i
    refine ⟨tip _,?_⟩
    rw [tip_eq]
    simp only [edit,mem_insert_self,ite_true]
    generalize w.2 a = x at ha ⊢
    rcases x with y|⟨z,u,m⟩
    · exact ⟨rfl,le_rfl,le_rfl⟩
    exact False.elim (Nat.succ_ne_zero m ha)
  obtain ⟨j,hj⟩ := old_pad (edit w t V) (Room.site (w.2 a) t) B i
  exact ⟨j,by simpa only [edit,mem_insert,hi,false_or] using hj⟩

def changeFee (t : Spacing) := unitVolume * (log t.val⁻¹ + 3)

theorem change_pos {t : Spacing} (ht : t.val ≤ 1) : 0 < changeFee t := by
  have hl := Real.log_nonneg ((one_le_inv₀ t.property).mpr ht)
  exact mul_pos unitVolume_pos (by positivity)

def hold (keep : Bool) (q : Flow.Sphere) (w : Flow.Family) := cond keep (pad w q) w

theorem hold_index (keep : Bool) (q : Flow.Sphere) (w : Flow.Family) (i : Fin w.1) :
    ∃ j, (hold keep q w).2 j = w.2 i := by
  cases keep
  · exact ⟨i,rfl⟩
  exact ⟨Fin.castAdd 1 i,by simp only [hold,Bool.cond_true,pad,join,Fin.append_left]⟩

theorem hold_count (keep : Bool) (q : Flow.Sphere) (w : Flow.Family) :
    count (hold keep q w).2 = count w.2 := by
  cases keep
  · rfl
  exact count_pad _ _

theorem hold_card (keep : Bool) (q : Flow.Sphere) (w : Flow.Family) :
    (hold keep q w).1 = w.1 + keep.toNat := by cases keep <;> rfl

theorem edit_step (keep : Bool) (q : Flow.Sphere) (hw : Carrier F b r X w) (hf : Fit F) (hb : b ≤ 1)
    {t : Spacing} (ht : t.val ≤ 1) (V : Finset (Fin w.1)) (hn : a ∉ V)
    (ha : (w.2 a).marks = 0) :
    gaps (hold keep q (edit w t (insert a V))).2 2 ≤ gaps (hold keep q (edit w t V)).2 2 + changeFee t := by
  have he₀ : (edit w t V).2 a = w.2 a := ite_eq_right hn
  obtain ⟨l,hl⟩ := hold_index keep q (edit w t V) a
  have he := hl.trans he₀
  have hp := (w.2 a).first_pos
  have hr := ((w.2 a).first_le F.ratio_ge).trans
    (le_mul_of_one_le_left ((w.2 a).last_pos F.ratio_ge).le hf.one)
  obtain ⟨x,_,hx⟩ := hw.2.2 a
  have hd : (w.2 a).first ≤ 2 := by
    linarith only [hr,hx,hb,norm_nonneg ((w.2 a).center-r • embed x)]
  have hu : 0 < t.val := t.property
  let v := seed (Room.site (w.2 a) t)
  have hi (i : Fin v.1) : radius ((v.2 i).center-((hold keep q (edit w t V)).2 l).center) ≤ (w.2 a).first := by
    rw [he]
    exact (radial_zero _).le.trans hp.le
  have hl := append_gap (w := hold keep q (edit w t V)) l hi (by rw [he])
    (mul_pos hu hp) (fun _ => le_rfl) (mul_le_of_le_one_left hp.le ht) hd
  change _ ≤ _ + (1:ℕ) * (unitVolume * (log ((w.2 a).first/(t.val*(w.2 a).first)) + 3)) at hl
  rw [Nat.cast_one,one_mul,show (w.2 a).first/(t.val*(w.2 a).first) = t.val⁻¹ by field_simp] at hl
  have h₀ : Below F.ratio.val (hold keep q (edit w t (insert a V)))
      (pad (hold keep q (edit w t V)) (Room.site (w.2 a) t)) := by
    cases keep
    · exact edit_before _ t V ha
    exact Room.edit_below _ q ha t V
  exact (h₀.gap 2).trans hl

theorem edit_gap (keep : Bool) (q : Flow.Sphere) (hw : Carrier F b r X w) (hf : Fit F) (hb : b ≤ 1)
    {t : Spacing} (ht : t.val ≤ 1) (V : Finset (Fin w.1)) (ha : ∀ i ∈ V, (w.2 i).marks = 0) :
    gaps (hold keep q (edit w t V)).2 2 ≤ gaps (hold keep q w).2 2 + V.card * changeFee t := by
  induction V using Finset.induction_on with
  | empty =>
    have he : edit w t ∅ = w := by cases w; simp [edit]
    rw [he,card_empty,Nat.cast_zero,zero_mul,add_zero]
  | @insert i V hn ih =>
    have h₁ := edit_step keep q hw hf hb ht V hn (ha i (mem_insert_self _ _))
    have h₂ := ih (fun j hj => ha j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact h₁.trans (add_le_add h₂ le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
