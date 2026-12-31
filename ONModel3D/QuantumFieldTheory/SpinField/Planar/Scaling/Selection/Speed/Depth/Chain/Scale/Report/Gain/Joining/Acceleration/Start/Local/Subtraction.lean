module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Piece

/-! The vacuum subtraction leaves the old graph intact, but still records the position. Its scalar coefficient already contains the centred arm reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}
variable {C D : ℝ}


def subtraction (F : Frame κ) (T b : ℝ) (p : Flow.Family × Space) :=
  (vacant F T b).indicator (fun q => ((tone F T b q.1 q.2).val ^ 3)⁻¹) p

namespace Placement

variable (p : Placement F u r U T b)

def subtract (X : Finset Site) : Image F u r X b ((T*F.period)^3) where
  action w _ := w
  weight w z := subtraction F T b (w.val,z)
  measurable_action := measurable_fst
  measurable_weight := ((((measurable_subtypeVal.comp
    (tone_measurable F T b)).pow_const 3).inv).indicator
      (vacant_measurable F T b)).comp
        ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  pos := p.spacing
  lower := p.cap_pos
  small := p.cap_le
  nonneg := pow_nonneg (mul_nonneg (zero_le_one.trans p.fraction) F.period_pos.le) _
  major w z := by
    by_cases h : (w.val,z) ∈ vacant F T b
    · rw [subtraction,indicator_of_mem h,abs_of_pos
        (inv_pos.mpr (pow_pos (tone F T b w.val z).property 3))]
      exact cubic F p.fraction p.cap_pos _ _
    rw [subtraction,indicator_of_notMem h,abs_zero]
    exact mul_nonneg (inverse_nonneg p.cap_pos _ _)
      (pow_nonneg (mul_nonneg (zero_le_one.trans p.fraction) F.period_pos.le) _)
  support _ _ _ _ _ _ hw := hw.enlarge le_rfl (Finset.subset_insert ..)

theorem subtract_eval (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.subtract X).row.run w) f =
      ∫ z in region r X, subtraction F T b (w.val,z) * f (site r z,w) :=
  (p.subtract X).eval w f

end Placement

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
