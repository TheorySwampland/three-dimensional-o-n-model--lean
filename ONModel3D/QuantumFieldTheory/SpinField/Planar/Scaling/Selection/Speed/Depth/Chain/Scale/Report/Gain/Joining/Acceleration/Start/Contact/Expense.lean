module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Bill

/-! Price transfer for the corrected point and its dual templates. The number of added marks is exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

def width (F : Frame κ) := 1 + (1 + capSize F)

def allowance (F : Frame κ) (T : Tuning κ) :=
  (width F : ℝ) + gapRate F.ratio.val * (unitVolume * 3 + toll F T)

theorem root_card (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (ha : (w.2 a).marks = 0) : (Flow.root w (w.2 a)).1.1 + 1 = w.1 := by
  have h := root_loss hf hw ha
  exact Nat.le_antisymm h.more h.less

theorem root_count (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (ha : (w.2 a).marks = 0) : count (Flow.root w (w.2 a)).1.2 = count w.2 := by
  change count (sift Differs (w.2 a) w).2 = _
  unfold count
  rw [sum_sift]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · subst i
    simp [ha]
  exact ite_eq_left (Grade.differs hf.one (of_fit hf).large (hw (Ne.symm hi)))

theorem output_count (h : Margins F T) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (ha : (w.2 a).marks = 0)
    (b : End F) (n : ℕ) :
    count (output F T b n (Flow.root w (w.2 a))).2 = count w.2 + n := by
  rw [output_eq h,count_join,segment_count hf,root_count hf hw ha]

theorem output_card (h : Margins F T) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val w.2) (ha : (w.2 a).marks = 0)
    (b : End F) (n : ℕ) :
    let v := output F T b n (Flow.root w (w.2 a))
    v.1 ≤ w.1 + width F ∧ w.1 ≤ v.1 + width F := by
  rw [output_eq h]
  have hc := root_card hf hw ha
  have ht := segment_card hf T b (Flow.root w (w.2 a)).2.1 n
  simp only [Flow.join,width]
  omega

theorem loss (h : Margins F T) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (ha : (w.2 a).marks = 0) (hl : (w.2 a).first ≤ 1/2) (b : End F) (n : ℕ) :
    Bill.Loss (width F) n (allowance F T+n*2)
      (fixed F (output F T b n (Flow.root w (w.2 a)))) (fixed F w) := by
  have ht := output_card h hf hw ha b n
  have hc := output_count h hf hw ha b n
  refine ⟨ht.1,ht.2,hc.ge.trans (Nat.le_add_right ..),?_⟩
  have hi := Nat.cast_le (α := ℝ) |>.mpr ht.1
  have hg := mul_le_mul_of_nonneg_left (output_gap h hf b n hl) (gapRate_pos F.ratio.val).le
  have hr := mul_le_mul_of_nonneg_right (log_budget F.ratio_ge) (Nat.cast_nonneg n (α := ℝ))
  simp only [fixed,Slot.size,allowance,hc,Nat.cast_add]
  rw [Nat.cast_add] at hi
  linarith only [hi,hg,hr]

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
