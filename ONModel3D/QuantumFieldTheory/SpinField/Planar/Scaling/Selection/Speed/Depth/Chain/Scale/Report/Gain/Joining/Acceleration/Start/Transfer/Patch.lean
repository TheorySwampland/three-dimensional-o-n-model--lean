module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Puff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Natural

/-! Pay for the auxiliary ball before applying the local insertion and integrating its position in one shell. -/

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

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

def atBall (F : Frame κ) (T : Tuning κ) : Map SiteAt Place :=
  pull (Passage.anchorCost_pos F T).le (padRatio F T) (measurable_padRatio ..)
    (location F T) (measurable_location ..)

def patch (F : Frame κ) (T : Tuning κ) (hK : 0 ≤ K) : Map Level Place :=
  (average volume (density F T) (measurable_density F T) hK).comp (atBall F T)

theorem patch_normal (F : Frame κ) (T : Tuning κ) (hK : 0 ≤ K) :
    Normal (patch F T hK) :=
  (average_normal (measurable_density F T) hK).comp
    (normal_control _ (measurable_padRatio F T) (measurable_location F T))

variable {p : Root}

theorem patch_eval (h : Ample F T K) (hs : Setup F T u) (hK : 0 ≤ K)
    (hw : Carrier F u r X p.2.2) (hm : IsPoint p.2.2 p.2.1)
    (f : Table.Map Place) (n : ℕ) :
    patch F T hK f (p,n) = ∫ y : Point 2,
      density F T ((p,n),y) * (padRatio F T ((p,n),y) * f (location F T ((p,n),y))) := by
  refine (average_exact (measurable_density F T)
    (fair h hs.fit hs.templates hw hm n) hK (atBall F T f)).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : ((p,n),y) ∈ domain F T
  · exact congrArg (density F T ((p,n),y) * ·)
      (pull_exact (Passage.anchorCost_pos F T).le (measurable_padRatio F T)
        (measurable_location F T) f _ (padRatio_le hs hw hm hy))
  simp only [density,Set.indicator_of_notMem hy,zero_mul]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
