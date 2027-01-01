module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each of the two pieces at a marked sphere is legal and can be closed by the template on the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

variable {side : Bool} {a₀ : Fin w.1}
open Motor (word capped hull opposite)

structure Pane (F : Frame κ) (side : Bool) (w : Family) (q : Sphere) : Prop where
  proper : Proper F w
  power : ∃ p : ℤ, q.2.val = F.period^p
  position : ∀ i, cond side (Inside F.protect F.ratio.val q (w.2 i))
    (Outside F.protect F.ratio.val q (w.2 i))

theorem Proper.half (hw : Proper F w) (hf : Fit F) (hm : IsMark w m)
    {l : ℕ} (i : Fin l) (side : Bool) :
    let p := Motor.half F side ((w,i),m)
    Pane F side p.1 p.2 := by
  obtain ⟨a,hc⟩ := cut_at hf hw.legal hm
  cases side
  · exact ⟨⟨hc.outer_legal,hc.tuned_outer hw.tuned⟩,hc.power hw.tuned,hc.outside⟩
  exact ⟨⟨hc.inner_legal,hc.tuned_inner hw.tuned⟩,hc.power hw.tuned,hc.inside⟩

theorem fits_word (hf : Fit F) (side : Bool) (b : Fin F.ends.count) : Fits (word F side b) := by
  cases side
  · exact fits_inner hf b
  exact fits_outer hf b

theorem word_size (F : Frame κ) (side : Bool) (b : Fin F.ends.count) :
    (word F side b).size ≤ capSize F := by
  cases side
  · exact inner_size F b
  exact outer_size F b

theorem word_cluster (hf : Fit F) (side : Bool) (b : Fin F.ends.count) (q : Sphere) :
    Cluster F.ratio.val (capSize F) 4 F.ends.unit.val q
      ((word F side b).at F.ends.unit q) :=
  (fits_word hf side b).cluster hf (word_size F side b) q

theorem Pane.close (h : Pane F side w q) (hf : Fit F)
    (hp : Slot.Placement F (1/3)) (b : Fin F.ends.count) :
    Proper F (capped F side b (w,q)) := by
  refine ⟨Legal.join h.proper.legal ?_ ?_,
    Slot.tuned_join F h.proper.tuned (tuned_pattern hp h.power _)⟩
  · cases side
    · exact (hf.inner b).legal q
    exact (hf.outer b).legal q
  cases side
  · exact fun i j => ((inner_small hf q b j).free (h.position i)).symm
  exact fun i j => Or.inl (Inside.apart_template (h.position i) hf b j)

theorem Pane.enclose (h : Pane F true w q) (hm : Margins F N) (hf : Fit F)
    (hp : Slot.Placement F (1/3)) (b : Fin F.ends.count) :
    Enclosure F (capped F true b (w,q)) (hull F N q) := by
  have hq : ∃ p : ℤ, (F.tone N.margin).val = F.period^p := ⟨N.margin,rfl⟩
  refine ⟨h.close hf hp b,power_mul hq h.power,fun i => ?_⟩
  have hb : 5 * q.2.val ≤ (hull F N q).2.val / F.protect := by
    rw [le_div_iff₀ (of_fit hf).pos,hull_size,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hm.five hf) q.2.property.le
  refine lt_of_lt_of_le ?_ hb
  cases i using Fin.addCases with
  | left i =>
    simp only [capped,join,Fin.append_left]
    exact lt_trans (Inside.localAt (q := q) (h.position i) (of_fit hf))
      (lt_mul_of_one_lt_left q.2.property (by norm_num : (1:ℝ) < 5))
  | right i =>
    simp only [capped,join,Fin.append_right]
    exact (upper_template hf q b i).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
