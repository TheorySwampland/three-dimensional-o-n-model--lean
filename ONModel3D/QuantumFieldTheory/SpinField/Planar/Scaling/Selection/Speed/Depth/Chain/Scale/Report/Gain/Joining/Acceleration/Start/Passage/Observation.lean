module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reserve a single observation unit on the inner region of an exterior half. It depends only on the cut radius, even for a cap with no magnetic legs. -/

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
variable {y : Point 2} {m : Fin F.ends.count}

def edgeUnit (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) :=
  F.tone (F.octave (s.2.val / extent F T / F.period^T.fine))

def edge (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) (y : Point 2) : Flow.Sphere :=
  (y,edgeUnit F T s)

theorem measurable_edgeUnit (F : Frame κ) (T : Tuning κ) : Measurable (edgeUnit F T) :=
  (measurable_from_top (f := F.tone)).comp (F.measurable_octave.comp
    (((measurable_subtypeVal.comp measurable_snd).div_const _).div_const _))

theorem measurable_edge (F : Frame κ) (T : Tuning κ) :
    Measurable (fun p : Flow.Sphere × Point 2 => edge F T p.1 p.2) :=
  measurable_snd.prodMk ((measurable_edgeUnit F T).comp measurable_fst)

theorem edge_power (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) (y : Point 2) :
    ∃ p : ℤ, (edge F T s y).2.val = F.period^p := ⟨_,rfl⟩

theorem edge_small (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) :
    F.period^T.fine*(edgeUnit F T s).val ≤ s.2.val / extent F T :=
  (le_div_iff₀' (pow_pos F.period_pos _)).mp
    (octave_bounds F (div_pos (div_pos s.2.property (extent_pos F T)) (pow_pos F.period_pos _))).1

theorem edge_large (F : Frame κ) (T : Tuning κ) (s : Flow.Sphere) :
    s.2.val ≤ extent F T * reduction F T * (edgeUnit F T s).val := by
  have hh : s.2.val / extent F T / F.period^T.fine ≤ (edgeUnit F T s).val * F.period :=
    (octave_bounds F (div_pos (div_pos s.2.property (extent_pos F T)) (pow_pos F.period_pos _))).2.le
  rw [div_le_iff₀ (pow_pos F.period_pos _),div_le_iff₀ (extent_pos F T)] at hh
  exact hh.trans_eq (by unfold reduction; ring)

theorem edge_fits (h : Ample F T K) (hf : Fit F) (s : Flow.Sphere) :
    8*(edgeUnit F T s).val ≤ s.2.val := by
  have hu : 8 ≤ 32*F.protect := by linarith only [hf.protect]
  have hp : 8 ≤ F.period^T.fine := hu.trans ((le_mul_of_one_le_right
    ((by norm_num : (0:ℝ) ≤ 8).trans hu) (one_le_pow₀ F.period_gt.le)).trans h.margins.fine)
  exact (mul_le_mul_of_nonneg_right hp (edgeUnit F T s).property.le).trans
    ((edge_small F T s).trans (div_le_self s.2.property.le (extent_one F T)))

theorem edge_entry (h : Ample F T K) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (ha : Avoids F T w y) (hl : Lower (s.2.val / extent F T) y w) :
    Entry F.protect F.ratio.val (edge F T s y) (F.finer T.finer) w := by
  have hM := one_le_pow₀ (n := T.hollow) F.period_gt.le
  have hh : 32*F.protect*F.period^T.hollow*(edge F T s y).2.val ≤ s.2.val / extent F T :=
    (mul_le_mul_of_nonneg_right h.margins.fine (edgeUnit F T s).property.le).trans (edge_small F T s)
  refine ⟨hw,fun i => ?_,inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le),fun i hi => ?_⟩
  · have hA := (of_fit hf).pos
    have hu : 16*F.protect ≤ 32*F.protect*F.period^T.hollow :=
      (show 16*F.protect ≤ 32*F.protect by linarith only [hA]).trans
        (le_mul_of_one_le_right (by positivity) hM)
    exact (mul_le_mul_of_nonneg_right hu (edge F T s y).2.property.le).trans (hh.trans (hl i))
  rw [radius_flip]
  exact avoid_estimate (of_fit hf).one hM (w.2 i).first_pos (edge F T s y).2.property
    (pow_pos F.period_pos T.finer) (ha i hi) (hh.trans (hl i)) h.margins.finer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
