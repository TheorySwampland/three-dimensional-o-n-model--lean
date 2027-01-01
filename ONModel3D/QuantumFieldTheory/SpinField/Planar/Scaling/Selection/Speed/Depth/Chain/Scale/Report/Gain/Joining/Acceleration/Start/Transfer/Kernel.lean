module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! The translated shell operator supplies a localized insertion on every connected support. The analytic reverse sum recovers its original action on each exterior table. -/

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

open scoped NNReal
open Precision.Seed (Bare)

variable {B : ℝ → Operator} {a₀ θ : Wide} {s : ℝ≥0} {t : ℝ}
    (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

def rows (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x))
    (X : Finset Site) (a : Wide) (n : ℕ) : Local.Row F u r X (K^(n+1)) :=
  (point (law_coeff e hs h n) (e.bound n) a X).row

def bare (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (X : Finset Site) :
    Bare F u r X a₀ θ K :=
  Bare.ofRows hw hK (rows e hs h X)

def rooted (e : Expansion B K s t) (hs : 0 < s) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (H : ℝ) :
    Bare.Rooted F u r H a₀ θ K :=
  Bare.Rooted.ofRows hw hK (fun X _ _ => rows e hs h X)

theorem kernel_eval (ha : a₀.val ≤ a.val) (n : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare e hs h hw hK X).run a n w) f =
      ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        e.z n (test f (mark m w)) (a,m,w.val) else 0 :=
  point_eval (law_coeff e hs h n) (e.bound n) ha w f

theorem reverse (ht : ‖t‖ < (s:ℝ)) (ha : a₀.val ≤ a.val) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n : ℕ => (-t)^n * N.eval _ ((bare e hs h hw hK X).run a n w) f)
      (∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        B 0 (test f (mark m w)) (a,m,w.val) else 0) := by
  have he := e.sum (-t) (by rwa [norm_neg])
  rw [add_neg_cancel] at he
  have hh (m : ℕ) : HasSum (fun n => (-t)^n *
      (if IsPoint w.val m then e.z n (test f (mark m w)) (a,m,w.val) else 0))
      (if IsPoint w.val m then B 0 (test f (mark m w)) (a,m,w.val) else 0) := by
    by_cases hm : IsPoint w.val m
    · simp only [ite_eq_left hm]
      let L := (ContinuousLinearMap.apply ℝ ℝ (test f (mark m w))).comp (atRow (a,m,w.val))
      exact (he.mapL L).congr_fun fun n => by rw [map_smul]; rfl
    simp only [ite_eq_right hm,mul_zero]
    exact hasSum_zero
  refine (hasSum_sum (s := Finset.range w.val.1) fun i _ => hh i).congr_fun fun n => ?_
  rw [kernel_eval e hs h hw hK ha,Finset.mul_sum]

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
