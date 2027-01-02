module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Radius
import Mathlib.Tactic.Linarith

/-! Charge the inverted insertion at the same radius as each reflected leg. No scale chosen here depends on its location in the inner ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Network Network.Flow
open Network.Flow.Room (Proper)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Selection.Letter.Period.Magnetic.Short (Cloud locations units)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Selection.Letter.Period.Magnetic.Insertion (depth colorAt)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {d s a : Spacing} {w : Flow.Family} {x y : Point 2}

set_option maxHeartbeats 950000

open Exterior (reflected away_from_pole)
open Network.Flow.Room (Entry SoundAt Ample)
local notation "v₀" => imageWord w x s

theorem Units.distance (h : Units F w x s) (hf : 1 ≤ F.protect)
    (hy : QFTInfra.Foundation.radius y ≤ s.val) (i : Fin w.1) :
    16*F.protect*s.val < QFTInfra.Foundation.radius (reflected (locations w) x i - y) := by
  have ht := Room.triangle (reflected (locations w) x i) y 0
  rw [sub_zero y] at ht
  linarith only [ht,h.clear i,hy,mul_le_mul_of_nonneg_right hf s.property.le,
    show 0 < s.val from s.property]

theorem Units.entry (h : Units F w x s) (hf : 1 ≤ F.protect)
    (hy : QFTInfra.Foundation.radius y ≤ s.val) (T : Tuning κ) :
    Entry F.protect F.ratio.val (y,s) (F.finer T.finer) v₀ := by
  have ht := F.finer_le T.finer
  refine ⟨h.proper.legal,fun i => ?_,ht,fun i _ => ?_⟩
  · refine le_max_of_le_left ?_
    rw [Network.Flow.radius_flip]
    exact (h.distance hf hy i).le
  change s.val + F.protect*((F.finer T.finer).val*s.val) <
    QFTInfra.Foundation.radius (reflected (locations w) x i - y)
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left s.property.le ht) (zero_le_one.trans hf)
  linarith only [hh,h.distance hf hy i,mul_le_mul_of_nonneg_right hf s.property.le,
    show 0 < s.val from s.property]

theorem Units.sound (h : Units F w x s) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (ha : Ample F T F.bound) (hy : QFTInfra.Foundation.radius y ≤ s.val) :
    SoundAt F T F.bound (v₀,(y,s)) :=
  ha.soundAt hf hp h.power h.proper.tuned (h.entry hf.one hy T)

theorem remote (w : Flow.Family) (x : Point 2) (s : Spacing) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      y ∉ Set.range (locations w) ∧ y ≠ x ∧
      QFTInfra.Foundation.radius (UniqueCFT.Kelvin.inv (y-x)) ≤ s.val ∧
      (QFTInfra.Foundation.radius (y-x))⁻¹ ≤ 2*(QFTInfra.Foundation.radius y)⁻¹ := by
  obtain ⟨R,hR,h⟩ := away_from_pole (locations w) x (half_pos s.property)
  refine ⟨R,hR,fun y hy => ?_⟩
  obtain ⟨he,hx,hm,hn⟩ := h y hy
  exact ⟨he,hx,(Current.Multiple.radius_le_norm _).trans (by linarith only [hm]),hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
