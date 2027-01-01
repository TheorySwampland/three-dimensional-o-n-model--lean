module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Sound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The selected sphere may enter the diagram whenever the point avoids the magnetic contact balls. -/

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

def Avoids (F : Frame κ) (N : Tuning κ) (w : Family) (y : Point 2) : Prop :=
  ∀ i, (w.2 i).marks = 0 → (w.2 i).first ≤ F.period^N.hollow * radius (y-(w.2 i).center)

theorem avoid_estimate (hA : 1 ≤ A) (hM : 1 ≤ M) (hr : 0 < r) (hd : 0 < d)
    (hL : 0 < L) (hu : r ≤ M * a) (hv : 32*A*M*d ≤ max a r)
    (hl : 32*A*M ≤ L) : d + A * (L⁻¹*r) < a := by
  have ha : 0 < a := pos_of_mul_pos_right (hr.trans_le hu) (zero_le_one.trans hM)
  have h₁ : 32*A*d ≤ a := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hM)
    calc
      M * (32 * A * d) = 32 * A * M * d := by ring
      _ ≤ M*a := hv.trans (max_le (le_mul_of_one_le_left ha.le hM) hu)
  have h₂ : 32*A*(L⁻¹*r) ≤ a := by
    calc
      _ = 32*A*r/L := by ring
      _ ≤ a := by
        rw [div_le_iff₀ hL]
        exact (mul_le_mul_of_nonneg_left hu
          (mul_nonneg (by norm_num) (zero_le_one.trans hA))).trans
            ((show 32*A*(M*a) = 32*A*M*a by ring).le.trans
              ((mul_le_mul_of_nonneg_right hl ha.le).trans_eq (mul_comm L a)))
  linarith only [ha,h₁,h₂,le_mul_of_one_le_left hd.le hA]

theorem Margins.buffer (h : Margins F N) (i : Fin w.1) (y : Point 2) :
    32 * F.protect * F.period^N.hollow * (F.around N.fine w y).2.val ≤
      max (radius (y-(w.2 i).center)) (w.2 i).first :=
  (mul_le_mul_of_nonneg_right h.fine (F.around N.fine w y).2.property.le).trans
    ((around_le F N.fine (Nat.ne_of_gt (Fin.pos i)) y).trans (clearance_le y i))

theorem Margins.entry (h : Margins F N) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (ha : Avoids F N w y) :
    Entry F.protect F.ratio.val (F.around N.fine w y) (F.finer N.finer) w := by
  have hM := one_le_pow₀ (n := N.hollow) F.period_gt.le
  refine ⟨hw,fun i => ?_,inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le),fun i hi => ?_⟩
  · have hA := (of_fit hf).pos
    have hu : 16*F.protect ≤ 32*F.protect*F.period^N.hollow :=
      (show 16*F.protect ≤ 32*F.protect by linarith only [hA]).trans
        (le_mul_of_one_le_right (by positivity) hM)
    exact (mul_le_mul_of_nonneg_right hu (F.around N.fine w y).2.property.le).trans
      (h.buffer i y)
  rw [radius_flip]
  exact avoid_estimate (of_fit hf).one hM (w.2 i).first_pos (F.around N.fine w y).2.property
    (pow_pos F.period_pos N.finer) (ha i hi) (h.buffer i y) h.finer

theorem Ample.around (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) (ha : Avoids F N w y) :
    SoundAt F N K (w,F.around N.fine w y) :=
  h.soundAt hf hp (around_power F N.fine w y) hw.tuned (h.margins.entry hf hw.legal ha)

theorem Margins.avoids (h : Margins F N) (hy : ((w,s),y) ∈ F.bulkSet N) : Avoids F N w y := by
  intro i hi
  have ho : IsPoint w i.val := ⟨i.isLt,by rw [slot_eq]; exact hi⟩
  have ht : F.pit N ((slot w (Nat.pair i.val 0)).center,(slot w (Nat.pair i.val 0)).scaleOf) ≤
      radius (y-(slot w (Nat.pair i.val 0)).center) := hy.2 i.val ho
  rw [slot_eq,h.pit,div_le_iff₀ (pow_pos F.period_pos _),mul_comm] at ht
  exact ht

theorem Ample.bulk_sound (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) (hy : ((w,s),y) ∈ F.bulkSet N) :
    SoundAt F N K (w,F.around N.fine w y) := h.around hf hp hw (h.margins.avoids hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
