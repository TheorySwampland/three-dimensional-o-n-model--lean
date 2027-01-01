module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! Use the marked rows on any finite support and on the centered supports of the translation system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer.Shell (test)
open Precision.Seed (Bare)

variable {B : ℝ → Operator} {ρ : ℝ≥0} {t : ℝ} {θ : Wide}
    (e : Expansion B K ρ t) (hs : 0 < ρ) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

def rows (X : Finset Site) (a : Wide) (n : ℕ) : Local.Row F u r X (K^(n+1)) :=
  row (law_coeff e hs h n) (e.bound n) a X

def bare (e : Expansion B K ρ t) (hs : 0 < ρ) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (X : Finset Site) :
    Bare F u r X a₀ θ K :=
  Bare.ofRows hw hK (rows e hs h X)

def rooted (e : Expansion B K ρ t) (hs : 0 < ρ) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K) (H : ℝ) :
    Bare.Rooted F u r H a₀ θ K :=
  Bare.Rooted.ofRows hw hK (fun X _ _ => rows e hs h X)

theorem kernel_eval (ha : a₀.val ≤ a.val) (n : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((bare e hs h hw hK X).run a n w) f =
      ∑ m ∈ markSet w.val, e.z n (test f (mark m w)) (a,m,w.val) :=
  row_eval (law_coeff e hs h n) (e.bound n) ha w f

theorem translate (z : ℝ) (hz : ‖z‖ < (ρ:ℝ)) (ha : a₀.val ≤ a.val)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n : ℕ => z^n * N.eval _ ((bare e hs h hw hK X).run a n w) f)
      (∑ m ∈ markSet w.val, B (t+z) (test f (mark m w)) (a,m,w.val)) := by
  have hh (m : ℕ) : HasSum (fun n => z^n * e.z n (test f (mark m w)) (a,m,w.val))
      (B (t+z) (test f (mark m w)) (a,m,w.val)) := by
    let L := (ContinuousLinearMap.apply ℝ ℝ (test f (mark m w))).comp (Transfer.atRow (a,m,w.val))
    exact ((e.sum z hz).mapL L).congr_fun fun n => by rw [map_smul]; rfl
  refine (hasSum_sum (s := markSet w.val) fun i _ => hh i).congr_fun fun n => ?_
  rw [kernel_eval e hs h hw hK ha,Finset.mul_sum]

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
