module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series

/-! Keep the actual finite posteriors at every radius before removing their scalar parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Cell

open Actual.Update.Power (Pair extract center)
open Actual.Jet (Panel curve point discount_power)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Actual.Update.Field (increment_sum)
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

set_option maxHeartbeats 850000


def diagonal (d : ℕ) (H V : Layers A) : Layers A :=
  fun r => mixed hc hq r d H V

def primary (v : ℕ → Pair A s) (n : ℕ) :=
  diagonal hc hq 0 (v n).1 (v n).1

def secondary (y v : ℕ → Pair A s) (n : ℕ) : Layers A :=
  ∑ d ∈ range n, extract ((n+1)^2) n fun t =>
    diagonal hc hq (d+1) (curve y n t).1 (signal v n t).1

def finite (y v : ℕ → Pair A s) (n : ℕ) : Layers A :=
  primary hc hq v n + secondary hc hq y v n

def track (s : ℕ) : Layers A →ₗ[ℝ] Pair A s :=
  (LinearMap.inl ℝ (Layers A) (Row A s)).comp Update.Field.increment

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem track_apply (s : ℕ) (H : Layers A) :
    track s H = (Update.Field.increment H,0) := rfl

variable {a : ℕ → Letters A} {κ : ℝ}

theorem secondary_eq (hκ : 0 < κ) (ha : ∀ j, Lower (a j) κ)
    (Y : Actual.Jet.Field a) (F : Actual.Jet.Law A s)
    (V : Actual.Jet.Field a) (T : Actual.Jet.Law A s) (n j : ℕ) :
    zeroMean (a (j+1)) (Update.Field.increment
      (secondary hc (positive (ha j) hκ)
        (point hκ ha Y F j) (point hκ ha V T j) n)) =
      (source hc hκ ha Y F V T n j).1 := by
  change center (a (j+1)) _ = _
  simp only [secondary,extract,map_sum,map_smul,source,term,Prod.fst_sum,Prod.smul_fst,direction]
  rfl

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
