module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! The same localized analytic insertion applies on every connected support and every measurable part of the new cell. The reverse sum recovers the integral before recentering. -/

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

open scoped NNReal

variable {x : ℝ → Kernel} {s : ℝ≥0} {t : ℝ} {θ a₀ : Wide}
    {E : Set (Flow.Family × Space)}

open Precision.Seed (Bare)

def bare (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (X : Finset Site) :
    Bare F u r X a₀ θ (rate F T b r K) :=
  Bare.ofRows hw (rate_one F T b r hK) (rows hb hE e hs h X)

def rooted (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (H : ℝ) :
    Bare.Rooted F u r H a₀ θ (rate F T b r K) :=
  Bare.Rooted.ofRows hw (rate_one F T b r hK) (fun X _ _ => rows hb hE e hs h X)

variable (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem kernel_eval (ha : a₀.val ≤ a.val) (n : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f =
      ∫ y in region r X, weight F T b a E w.val y * placed (e.z n) F T b a f w.val y :=
  row_eval (law_coeff e hs h n) hb hE ha w f

theorem reverse (ht : ‖t‖ < (s:ℝ)) (ha : a₀.val ≤ a.val) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n : ℕ => (-t)^n * N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f)
      (∫ y in region r X, weight F T b a E w.val y * placed (x 0) F T b a f w.val y) := by
  have he := (e.sum (-t) (by rwa [norm_neg])).mapL (observed hb T a hE w f)
  rw [add_neg_cancel,observed_run (h 0).normal,eval] at he
  exact he.congr_fun fun n => by
    rw [map_smul,smul_eq_mul,observed_run (h := e.normal n),eval,kernel_eval hb hE e hs h hw hK ha]

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
