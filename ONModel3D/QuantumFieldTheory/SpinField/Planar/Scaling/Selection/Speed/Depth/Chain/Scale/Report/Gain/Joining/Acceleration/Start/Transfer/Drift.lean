module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index

/-! Compute the signed change of unit from the physical motor. A site-independent observation gives precisely the count of magnetic legs. -/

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

namespace Drift

def read (w : Fiber F u r X) (V : Site → Values) :=
  ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then V (Shell.mark m w) w.val else 0

theorem read_const (w : Fiber F u r X) (V : Values) :
    read w (fun _ => V) = (pointCount w.val:ℝ) * V w.val := by
  rw [read,← Fin.sum_univ_eq_sum_range,pointCount,sift_card,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [IsPoint,i.isLt,slot_eq,true_and,Set.mem_ofPred_eq]
  split <;> simp

theorem read_test (w : Fiber F u r X) (P : Table.Map (Site × Fiber F u r X))
    (V : Site → Values)
    (hP : ∀ z, Slot.price F a.val z.2.val * P z = amount c z.2.val * V z.1 z.2.val) :
    Slot.price F a.val w.val * sum w P = amount c w.val * read w V := by
  rw [sum,read,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · exact hP (Shell.mark m w,w)
  rw [mul_zero,mul_zero]

end Drift

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d : ℕ} (M : Motor F T d o)

def drift (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (v : ℝ → Fin d → ℝ) (t : ℝ) :=
  -(∑ j, v t j * sampled M.drift a₀ x t j)

include e in
theorem drift_analytic {v : ℝ → Fin d → ℝ} (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (drift M a₀ x v) 0 := by
  unfold drift
  refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun j _ => ?_)
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).analyticAt _).comp hv).mul
    (((Table.eval j).analyticAt _).comp (sampled_analytic e M.drift))

include e in
theorem drift_form (v : ℝ → Fin d → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), drift M a₀ x v t =
      -(∑ j, v t j * M.drift.form (Start.Contact.raw F o a₀ x t) j) := by
  filter_upwards [sampled_form e M.drift rfl] with t h
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => congrArg (v t j * ·) (h _))

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
