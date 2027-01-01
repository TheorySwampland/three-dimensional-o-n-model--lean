module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Density

/-! Use the capped period-lattice radius in every occupied cell. The cap applies also to an empty diagram and does not truncate the admissible part of the cell. -/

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

structure Size (F : Frame κ) (u r b : ℝ) : Prop where
  spacing : 0 < r
  positive : 0 < b
  small : b ≤ 2
  room : r/2 + F.protect * b < u

theorem size_exists (hf : Fit F) (hr : 0 < r) (hu : r/2 < u) :
    ∃ b, Size F u r b := by
  have hp := (of_fit hf).pos
  let b := min 1 ((u-r/2)/F.protect/2)
  have hh : 0 < b := lt_min one_pos (half_pos (div_pos (sub_pos.mpr hu) hp))
  refine ⟨b,hr,hh,(min_le_left ..).trans one_le_two,?_⟩
  have ht : b < (u-r/2)/F.protect :=
    (min_le_right ..).trans_lt (half_lt_self (div_pos (sub_pos.mpr hu) hp))
  rw [lt_div_iff₀ hp] at ht
  linarith only [ht]

def bound (F : Frame κ) (T : Tuning κ) := F.period^T.fine

theorem bound_one (F : Frame κ) (T : Tuning κ) : 1 ≤ bound F T :=
  one_le_pow₀ F.period_gt.le

def ball (F : Frame κ) (T : Tuning κ) (b : ℝ) (w : Flow.Family) (y : Space) : Flow.Sphere :=
  (WithLp.ofLp y,tone F (bound F T) b w y)

theorem measurable_ball (F : Frame κ) (T : Tuning κ) (b : ℝ) :
    Measurable (fun p : Flow.Family × Space => ball F T b p.1 p.2) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_snd).prodMk
    (Local.tone_measurable ..)

def domain (F : Frame κ) (T : Tuning κ) : Set (Flow.Family × Space) :=
  {p | ((p.1,(WithLp.ofLp p.2,Frame.unit.2)),WithLp.ofLp p.2) ∈ F.bulkSet T}

theorem measurable_domain (F : Frame κ) (T : Tuning κ) : MeasurableSet (domain F T) := by
  have hm : Measurable (fun p : Flow.Family × Space => WithLp.ofLp p.2) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_snd
  exact ((measurable_fst.prodMk (hm.prodMk measurable_const)).prodMk hm)
    (F.measurableSet_bulkSet T)

theorem Size.kept (h : Size F u r b) (hf : Fit F) (T : Tuning κ) (w : Flow.Family)
    (y : Space) : Kept F u r (site r y) (ball F T b w y) :=
  lt_of_le_of_lt (add_le_add (Local.site_near h.spacing y)
    (mul_le_mul_of_nonneg_left ((Local.tone_le F (bound_one F T) h.positive w y).trans
      (Local.cap_le b w y)) (of_fit hf).pos.le)) h.room

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
