module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Channel

/-! For a fixed test the entire position integral is continuous linear in the insertion operator. Its action therefore commutes with moving-center Taylor summation. -/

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

variable {b : ℝ} {y : Space}

variable {B : Kernel} {a₀ : Wide} {E : Set (Flow.Family × Space)}

theorem test_norm (f : Table.Map (Site × Fiber F u r X)) (x : Site) :
    ‖Shell.test f x‖ ≤ ‖f‖ := by
  refine (Table.norm_le (norm_nonneg _)).mpr fun v => ?_
  exact (congrArg norm (N.pre_apply (Shell.target F u r X x)
    (Shell.measurable_target ..) f v)).trans_le (Table.norm_eval_le f _)

theorem placed_bound (B : Kernel) (T : Tuning κ) (b : ℝ) (a : Wide)
    (w : Flow.Family) (f : Table.Map (Site × Fiber F u r X)) (y : Space) :
    ‖placed B F T b a f w y‖ ≤ ‖f‖ * ‖B‖ :=
  (Table.norm_eval_le (B (Shell.test f (site r y))) _).trans
    ((B.le_of_opNorm_le_of_le le_rfl (test_norm f _)).trans_eq (mul_comm ..))

def testMap (T : Tuning κ) (b : ℝ) (a : Wide) (w : Flow.Family)
    (f : Table.Map (Site × Fiber F u r X)) : Kernel →L[ℝ] Table.Map Space :=
  LinearMap.mkContinuous
    { toFun := fun B => Table.ofBound _ ((placed_measurable B T b a f).comp
        (measurable_const.prodMk measurable_id)) (‖f‖ * ‖B‖) (placed_bound B T b a w f)
      map_add' := fun _ _ => Table.ext fun _ => rfl
      map_smul' := fun _ _ => Table.ext fun _ => rfl } ‖f‖
    fun B => (Table.norm_le (mul_nonneg (norm_nonneg f) (norm_nonneg B))).mpr
      (placed_bound B T b a w f)

def observed (hb : Size F u r b) (T : Tuning κ) (a : Wide) (hE : MeasurableSet E)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) : Kernel →L[ℝ] ℝ :=
  (N.eval _ (N.density (integrable hb T a hE w.val X))).comp (testMap T b a w.val f)

theorem observed_run (h : Normal B) (hb : Size F u r b) (T : Tuning κ)
    (a : Wide) (hE : MeasurableSet E) (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    observed hb T a hE w f B = N.eval _ (run h hb T a hE w) f := rfl

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
