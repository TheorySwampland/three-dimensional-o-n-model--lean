module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Row

/-! The registered part of the positional insertion on an already cleared sphere. Before registration its coefficient is simply the cubic multiplier times a price ratio. -/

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


def restrictDensity (F : Frame κ) (i : Fin F.ends.count) (T b : ℝ) (η : Wide) (n : ℕ)
    (p : Flow.Family × Space) :=
  (vacant F T b).indicator (fun q => density F i T b η n q.1 q.2) p

namespace Placement

variable (p : Placement F u r U T b)

def piece (X : Finset Site) (i : Fin F.ends.count) (η : Wide) (n : ℕ) :
    Image F u r X b (charge F i T b * (1/4)^n) where
  action w z := (output i T b n w z).2
  weight w z := restrictDensity F i T b η n (w.val,z)
  measurable_action := (output_measurable i T b n).snd
  measurable_weight := ((density_measurable F i T b η n).indicator
    (vacant_measurable F T b)).comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)
  pos := p.spacing
  lower := p.cap_pos
  small := p.cap_le
  nonneg := mul_nonneg (charge_pos F i p.fraction b).le (by positivity)
  major w z := by
    by_cases h : (w.val,z) ∈ vacant F T b
    · rw [restrictDensity,indicator_of_mem h]
      exact density_bound p.fit _ p.fraction p.cap_pos p.cap_le η n _ _
    rw [restrictDensity,indicator_of_notMem h,abs_zero]
    exact mul_nonneg (inverse_nonneg p.cap_pos _ _)
      (mul_nonneg (charge_pos F i p.fraction b).le (by positivity))
  support w z hz h Y hy hw := by
    have hc : (w.val,z) ∈ vacant F T b := by
      by_contra hn
      exact h (indicator_of_notMem hn _)
    exact (p.support hy hw hz hc i n).2

theorem piece_eval (i : Fin F.ends.count) (η : Wide) (n : ℕ)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.piece X i η n).row.run w) f =
      ∫ z in region r X, restrictDensity F i T b η n (w.val,z) * f (output i T b n w z) :=
  (p.piece X i η n).eval w f

end Placement

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
