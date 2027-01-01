module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Points in a contact shell avoid all magnetic legs left in the exterior and also the new leg at the bottom of the chain. -/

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

variable {d₀ : Fin 2}

structure Contact (F : Frame κ) (N : Tuning κ) (q s : Sphere) (y : Point 2) : Prop where
  center : s.1 = q.1
  small : s.2.val ≤ q.2.val
  far : (F.finer N.soft).val * s.2.val ≤ radius (y-q.1)
  near : radius (y-q.1) < s.2.val / 2

theorem Margins.contact (h : Margins F N) (hf : Fit F)
    (hy : (((w,q,d₀),n),y) ∈ F.shells N) : Contact F N q (bottom F.ratio q n) y := by
  have hr : 0 < q.2.val := q.2.property
  have hb : 0 < F.ratio.val := F.ratio.property
  have hu := F.period_pos
  have hp : F.period^N.hollow * F.ratio.val ≤ F.period^N.soft := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb.le
      (show 1 ≤ 32*F.protect by linarith only [hf.one])) (pow_pos hu N.hollow).le).trans h.soft
  obtain ⟨h₁,h₂⟩ := hy
  change F.pit N q * (F.ratio.val^(n+1))⁻¹ ≤ radius (y-q.1) at h₁
  change radius (y-q.1) < F.pit N q * (F.ratio.val^n)⁻¹ at h₂
  rw [h.pit,pow_succ] at h₁
  rw [h.pit] at h₂
  refine ⟨rfl,(line_in F.ratio_ge q n).le,?_,?_⟩
  · rw [bottom_val]
    refine le_trans ?_ h₁
    change (F.period^N.soft)⁻¹ * ((F.ratio.val^n)⁻¹ * q.2.val) ≤ _
    field_simp
    simpa only [mul_comm] using hp
  refine h₂.trans_le ?_
  rw [bottom_val]
  field_simp
  exact h.hollow_two hf

theorem Contact.old (h : Contact F N q s y) (hf : Fit F)
    (hc : ClearAt F w q) (i : Fin w.1) :
    s.2.val / 2 ≤ max (radius (y-(w.2 i).center)) (w.2 i).first ∧
    ((w.2 i).marks = 0 → (w.2 i).first ≤ radius (y-(w.2 i).center)) := by
  have hl := (w.2 i).first_le F.ratio_ge
  have ht := le_mul_of_one_le_left ((w.2 i).last_pos F.ratio_ge).le hf.one
  rcases hc.clear i with hi|hi
  · have hp : 0 < s.2.val := s.2.property
    have hd := triangle (w.2 i).center y q.1
    rw [radius_flip (w.2 i).center y] at hd
    have hz := (w.2 i).last_pos F.ratio_ge
    refine ⟨le_max_of_le_left ?_,fun _ => ?_⟩
    · linarith only [hd,hi,h.near,h.small,ht,hz]
    linarith only [hd,hi,h.near,h.small,ht,hl,hp]
  have hu := radial_pos (w.2 i).center q.1
  have hp : 0 < q.2.val := q.2.property
  refine ⟨le_max_of_le_right (by linarith only [hi,h.small,hu,hp,(w.2 i).hole_le hf.one]),?_⟩
  intro hm
  generalize w.2 i = x at hm hi hu
  rcases x with x|x
  · change _ + _ < (0:ℝ) at hi
    linarith only [hi,hu,hp]
  exact False.elim (Nat.succ_ne_zero _ hm)

theorem Contact.avoids (h : Contact F N q s y) (hf : Fit F)
    (hc : ClearAt F w q) (n : ℕ) (d₀ : Fin 2) :
    Avoids F N (join w (join (ring s n) (leafAt F N s d₀))) y := by
  have hm : 1 ≤ F.period^N.hollow := one_le_pow₀ F.period_gt.le
  refine avoid_join (fun i hi => ((h.old hf hc i).2 hi).trans
    (le_mul_of_one_le_left (radial_pos _ _) hm))
      (avoid_join (avoid_ring _ _ _ _ _) (fun i _ => ?_))
  change (F.finer N.soft).val*s.2.val ≤ F.period^N.hollow*radius (y-s.1)
  rw [h.center]
  exact h.far.trans (le_mul_of_one_le_left (radial_pos _ _) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
