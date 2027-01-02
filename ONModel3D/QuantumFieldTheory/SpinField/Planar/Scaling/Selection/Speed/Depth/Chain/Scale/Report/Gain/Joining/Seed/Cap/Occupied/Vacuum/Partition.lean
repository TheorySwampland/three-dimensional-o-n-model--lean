module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Summing over unobserved child words returns the original real partition at the very same tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset hiding expect
open MeasureTheory Reference
open Reflect.Readout (expect)
open Recovery.Letter (Word)
open Translation (Tilt Positive)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {m : ℕ} {V : Finset Site} {T : Tilt (Word A m)} {τ : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem unmarked (hp : Positive T τ) :
    expect T.base (Translation.weight T τ) = (T.partition τ).re := by
  have he : T.partition τ = (expect T.base (Translation.weight T τ) : ℂ) := by
    simp only [Translation.Tilt.partition,Translation.scan,hp.real,integral_complex_ofReal,expect]
  rw [he,Complex.ofReal_re]

variable {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ)
    (q : ∀ i, Word A m → E i)
    (hp : Positive T τ)
    (hq : ∀ x : ↥V → Word A m, O (fun i => q i (x i)) = Precision.Chart.exposed T τ V x)

include hp hq

theorem partition :
    O (fun i => ∑ w, Precision.Chart.price T τ i.val w • q i w) = (T.partition τ).re := by
  rw [Precision.Chart.graph_sum (J := fun _ => Word A m) O q
    (fun i => Precision.Chart.price T τ i.val),← unmarked hp]
  have he := Precision.Chart.expose (V := V) hp (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  refine sum_congr rfl fun w _ => ?_
  rw [hq,Precision.Chart.product,mul_comm]

theorem erase (K : Word A m → UniqueCFT.Report.Law A) (G : ∀ i, A → E i)
    (hr : Precision.Chart.represents O K q (fun i => Precision.Chart.price T τ i.val) G) :
    O (fun i => ∑ w, Precision.Chart.price T τ i.val w • q i w) =
      O (fun i => ∑ a, G i a) := by
  have he := Precision.Chart.valuation_one O K q G hp hr hq
  rw [Precision.Chart.valuation] at he
  simp only [mul_one] at he
  rw [partition O q hp hq,O.map_sum G,he,unmarked hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
