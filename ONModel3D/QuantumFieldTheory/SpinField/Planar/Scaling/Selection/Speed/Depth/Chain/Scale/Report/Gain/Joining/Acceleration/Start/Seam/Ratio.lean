module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Control

/-! Apply the two price ratios only on valid marked rows. A bounded extension elsewhere makes the operator analytic on a single space of tests. -/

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

open Transfer (Map Normal price_meas)
open Start.Passage (pairCost pairCost_pos)

def word (F : Frame κ) (b : Pair F) (j : Bool) : Root → Flow.Family :=
  cond j (padded F) (inner F b)

def limit (F : Frame κ) (j : Bool) := cond j (padCost F) (pairCost F)

theorem measurable_word (F : Frame κ) (b : Pair F) (j : Bool) :
    Measurable (word F b j) := by
  cases j
  · exact measurable_inner ..
  exact measurable_padded ..

theorem limit_pos (F : Frame κ) (j : Bool) : 0 < limit F j := by
  cases j
  · exact pairCost_pos _
  exact padCost_pos _

def ratio (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide) (p : Root) :=
  Transfer.price F false p.1 (outer F b p) * Transfer.price F true a₀ (word F b j p) / Transfer.price F false p.1 p.2.2

theorem measurable_ratio (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide) :
    Measurable (ratio F b j a₀) :=
  ((price_meas F false measurable_fst (measurable_outer ..)).mul
    (price_meas F true measurable_const (measurable_word ..))).div
      (price_meas F false measurable_fst (measurable_snd.comp measurable_snd))

theorem ratio_bound (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hu : u ≤ 1) (ha : a₀.val ≤ p.1.val) (b : Pair F) (j : Bool) :
    |ratio F b j a₀ p| ≤ limit F j := by
  rw [ratio,abs_of_pos (div_pos (mul_pos (Transfer.price_pos ..) (Transfer.price_pos ..))
    (Transfer.price_pos ..)),div_le_iff₀ (Transfer.price_pos ..)]
  cases j
  · exact cap_price hf hw hm hu ha b
  exact pad_price hf hw hm hu ha b

def retain (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide) : Map Root Root :=
  Transfer.pull (limit_pos F j).le (ratio F b j a₀) (measurable_ratio ..) id measurable_id

theorem retain_normal (F : Frame κ) (b : Pair F) (j : Bool) (a₀ : Wide) :
    Normal (retain F b j a₀) :=
  Transfer.normal_control _ (measurable_ratio ..) measurable_id

theorem retain_exact (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hu : u ≤ 1) (ha : a₀.val ≤ p.1.val) (b : Pair F) (j : Bool) (f : Table.Map Root) :
    retain F b j a₀ f p = ratio F b j a₀ p * f p :=
  Transfer.pull_exact _ (measurable_ratio ..) measurable_id f p (ratio_bound hf hw hm hu ha b j)

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
