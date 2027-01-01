module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Padded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Loss

/-! The output prices on the two sides of a split use different widths. The interior always takes the narrow scalar width. -/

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

def dropRatio (F : Frame κ) (j : Bool) (p : Place) :=
  carry F j (dropped F p) / carry F j p

def splitRatio (F : Frame κ) (j : Bool) (a₀ : Wide) (b : Pair F) (k : Bool) (p : Place) :=
  (if k then price F j p.1 (outer F b p) * carry F true (nextIn F a₀ b p)
    else carry F j (nextOut F b p) * price F true a₀ (inner F b p)) / carry F j p

theorem dropRatio_meas (F : Frame κ) (j : Bool) : Measurable (dropRatio F j) :=
  ((measurable_carry ..).comp (measurable_dropped F)).div (measurable_carry ..)

theorem splitRatio_meas (F : Frame κ) (j : Bool) (a₀ : Wide) (b : Pair F) (k : Bool) :
    Measurable (splitRatio F j a₀ b k) := by
  cases k
  · exact (((measurable_carry ..).comp (measurable_nextOut F b)).mul
      (price_meas F true measurable_const (measurable_inner F b))).div (measurable_carry ..)
  exact ((price_meas F j measurable_fst (measurable_outer F b)).mul
    ((measurable_carry ..).comp (measurable_nextIn F a₀ b))).div (measurable_carry ..)

def dropLimit (F : Frame κ) (K : ℝ) := max K (Passage.dropCost F)

def pairLimit (F : Frame κ) (K : ℝ) := max K (Passage.pairCost F)

theorem dropLimit_pos (F : Frame κ) (K : ℝ) : 0 < dropLimit F K :=
  (Passage.dropCost_pos F).trans_le (le_max_right ..)

theorem pairLimit_pos (F : Frame κ) (K : ℝ) : 0 < pairLimit F K :=
  (Passage.pairCost_pos F).trans_le (le_max_right ..)

def bypass (F : Frame κ) (j : Bool) (K : ℝ) : Map Place Place :=
  pull (dropLimit_pos F K).le (dropRatio F j) (dropRatio_meas ..)
    (dropped F) (measurable_dropped F)

def skip (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (b : Pair F) :
    Map Place Flow.Family :=
  pull (pairLimit_pos F K).le (splitRatio F j a₀ b true) (splitRatio_meas ..)
    (outer F b) (measurable_outer ..)

def descend (F : Frame κ) (j : Bool) (K : ℝ) (a₀ : Wide) (b : Pair F) : Map Place Place :=
  pull (pairLimit_pos F K).le (splitRatio F j a₀ b false) (splitRatio_meas ..)
    (nextOut F b) (measurable_nextOut ..)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
