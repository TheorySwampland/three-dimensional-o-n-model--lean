module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Bulk

/-! The standard opening buffer holds for all nearby marks at the capped scale. Each insertion adds exactly the site selected by the half-open cell partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)
open Passage (Kept SiteInput)

variable {b : ℝ} {y : Space}

theorem capped (b : ℝ) (i : Fin w.1) (y : Space) :
    cap b w y ≤ max (radius (WithLp.ofLp y-(w.2 i).center)) (w.2 i).first := by
  refine le_trans ?_ (clearance_le (WithLp.ofLp y) i)
  rw [cap,ite_eq_right (Nat.ne_of_gt (Fin.pos i)),clearance_eq]
  exact min_le_right _ _

theorem entry (h : Margins F T) (hf : Fit F) (hb : 0 < b)
    (hw : Legal F.protect F.ratio.val w.2) (hy : (w,y) ∈ domain F T) :
    Entry F.protect F.ratio.val (ball F T b w y) (F.finer T.finer) w := by
  let q := ball F T b w y
  have hm := one_le_pow₀ (n := T.hollow) F.period_gt.le
  have hp (i : Fin w.1) :
      32 * F.protect * F.period^T.hollow * q.2.val ≤
        max (radius (q.1-(w.2 i).center)) (w.2 i).first :=
    (mul_le_mul_of_nonneg_right h.fine q.2.property.le).trans
      ((Local.tone_small F (bound_one F T) hb w y).trans (capped b i y))
  refine ⟨hw,fun i => ?_,inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le),fun i hi => ?_⟩
  · have ha := (of_fit hf).pos
    have hu : 16*F.protect ≤ 32*F.protect*F.period^T.hollow :=
      (show 16*F.protect ≤ 32*F.protect by linarith only [ha]).trans
        (le_mul_of_one_le_right (by positivity) hm)
    exact (mul_le_mul_of_nonneg_right hu q.2.property.le).trans (hp i)
  rw [radius_flip]
  have hz : Avoids F T w (WithLp.ofLp y) :=
    h.avoids (s := (WithLp.ofLp y,Frame.unit.2)) hy
  exact avoid_estimate hf.one hm (w.2 i).first_pos q.2.property
    (pow_pos F.period_pos T.finer) (hz i hi) (hp i) h.finer

theorem site_input (h : Ample F T K) (hs : Setup F T u) (hb : Size F u r b)
    (hw : Carrier F u r X w) (hy : (w,y) ∈ domain F T) :
    SiteInput F T K u r (insert (site r y) X) w (ball F T b w y) := by
  have he := entry h.margins hs.fit hb.positive hw.1 hy
  exact ⟨⟨hw.enlarge le_rfl (Finset.subset_insert ..),site r y,Finset.mem_insert_self ..,
    hb.kept hs.fit T w y⟩,
    h.soundAt hs.fit hs.templates (q := ball F T b w y)
      ⟨F.octave (cap b w y / bound F T),rfl⟩ hw.2.1 he,he⟩

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
