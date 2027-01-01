module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Ratio

/-! Multiply an inner scalar by an outer transition, compensating the mark removed at this seam. -/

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

open Transfer (Map Normal)
abbrev Operator := Map Root Flow.Family

variable {D : Operator} {j : Bool} {z : Table.Map Root} {f : Table.Map Flow.Family}

def combine (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide) (c : ℝ)
    (z : Table.Map Root) (D : Operator) : Operator :=
  c • ((times z).comp ((retain F b j a₀).comp D))

theorem combine_normal (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide)
    (c : ℝ) (z : Table.Map Root) (h : Normal D) :
    Normal (combine F b j a₀ c z D) :=
  Transfer.smul_normal ((Transfer.normal_times z).comp ((retain_normal F b j a₀).comp h))

theorem combine_analytic (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide)
    (c : ℝ) {z : ℝ → Table.Map Root} {D : ℝ → Operator}
    (hz : AnalyticAt ℝ z 0) (hD : AnalyticAt ℝ D 0) :
    AnalyticAt ℝ (fun t => combine F b j a₀ c (z t) (D t)) 0 :=
  (analyticAt_const (v := c)).smul (Transfer.analytic_times hz
    (Transfer.analytic_comp analyticAt_const hD))

theorem combine_exact (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hu : u ≤ 1) (ha : a₀.val ≤ p.1.val) {U V : ℝ}
    (hz : Transfer.price F true a₀ (word F b j p) * z p = Transfer.amount c (inner F b p) * U)
    (hD : Transfer.price F false p.1 (outer F b p) * D f p = Transfer.amount c (outer F b p) * V) :
    Transfer.price F false p.1 p.2.2 * combine F b j a₀ c z D f p =
      Transfer.amount c p.2.2 * (U*V) := by
  change _ * (c * (z p * retain F b j a₀ (D f) p)) = _
  rw [retain_exact hf hw hm hu ha,← price_split hf hw hm b c,ratio]
  have h := Transfer.price_pos F false p.1 p.2.2
  calc
    _ = c * ((Transfer.price F true a₀ (word F b j p) * z p) *
        (Transfer.price F false p.1 (outer F b p) * D f p)) := by field_simp
    _ = _ := by rw [hz,hD]; ring

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
