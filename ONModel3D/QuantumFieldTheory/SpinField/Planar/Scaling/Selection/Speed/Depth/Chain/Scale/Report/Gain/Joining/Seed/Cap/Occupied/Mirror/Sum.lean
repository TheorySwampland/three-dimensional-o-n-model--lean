module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Exchange
import Mathlib.Tactic.Ring

/-! The numerator is the joint sum of word readings with the same price on each side and one shared reflection form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Packet.Sensor (D)
open Selection.Letter.Packet.Field (child)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Initial.Window (View)
open Precision.Chart.Child (indices)
open Precision.Visit (chartLayout dilation_width dilation parent together flatten_word)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Translation.Placement (Index Decoder tests)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)
open scoped Classical

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ}
    {m R K : ℕ} {v : Site} {V : Finset Site} (hk : 2 ≤ K)
open UniqueCFT.Report (Law)
open Occupied.Window (observe paired)
variable (a : Decoder Index (Word A m)) (t : Site → Word A m → ℝ)

theorem partition (hQ : Stress.ConformalLaw Q Δ) (N : ℕ) :
    Occupied.Window.paired a (normalizedLaw Q) Δ R v hk V t =
      ∑ x : (↥V → Word A m), ∑ y : (↥V → Word A m), pair (normalizedLaw Q) Δ m R v N
        (pattern a Δ R v hk x) (pattern a Δ R v hk y) * fee t x * fee t y := by
  let X (e : Probe → SpinTest 2) (x : (↥V → Word A m)) := pattern a Δ R v hk x ∘ Reference.Reflection.read e
  let Z (x y : (↥V → Word A m)) (ω : Field 2) :=
    X (reflectedAt Δ) x ω * X direct y ω * fee t x * fee t y
  have hZ (x y : (↥V → Word A m)) : Integrable (Z x y) (normalizedLaw Q).toMeasure :=
    (((pattern_square (Δ := Δ) (R := R) (v := v) hk a (normalizedLaw Q) (reflectedAt Δ) x).integrable_mul
      (pattern_square (Δ := Δ) (R := R) (v := v) hk a (normalizedLaw Q) direct y)).mul_const _).mul_const _
  have hm (x : (↥V → Word A m)) : Measurable (pattern a Δ R v hk x) :=
    Finset.measurable_prod _ fun i _ => (Occupied.Window.channel a Δ R v hk).measurable i.val (x i)
  calc
    _ = ∫ ω, ∑ x : (↥V → Word A m), ∑ y : (↥V → Word A m), Z x y ω ∂(normalizedLaw Q).toMeasure := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp only
      rw [sum_pattern,sum_pattern,sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [Z,X,Function.comp_apply]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hZ x y))]
      refine sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ (fun y _ => hZ x y)]
      refine sum_congr rfl fun y _ => ?_
      rw [unroll hQ _ _ _ _ (hm x) (hm y)]
      simp only [Z,integral_mul_const]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
