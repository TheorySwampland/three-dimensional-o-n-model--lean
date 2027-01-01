module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Full

/-! Expose just the rectangular letters. Every factor outside
this set, including the spherical chart, stays in the original integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Filter Reference MeasureTheory
open Finset hiding expect
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive weight)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m N : ℕ}
    {V : Finset Site} {T : Tilt (Word B m)} {s : ℝ}

def outside (T : Tilt (Word B m)) (s : ℝ) (V : Finset Site) (w : Site → Word B m) :=
  ∏ z ∈ T.zone \ V, price T s z (w z)

def cell (T : Tilt (Word B m)) (s : ℝ) (V : Finset Site) (x : ↥V → Word B m)
    (w : Site → Word B m) := if V.restrict w = x then outside T s V w else 0

def exposed (T : Tilt (Word B m)) (s : ℝ) (V : Finset Site) (x : ↥V → Word B m) :=
  expect T.base (cell T s V x)

omit [Fintype B] [Nonempty B] [MeasurableSingletonClass B] in
theorem split_weight (hp : Positive T s) (V : Finset Site) (w : Site → Word B m) :
    Translation.weight T s w = outside T s V w * product T s V (V.restrict w) := by
  have hd : Disjoint (T.zone \ V) V :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy
  have hs : T.zone ⊆ T.zone \ V ∪ V := by rw [sdiff_union_self_eq_union]; exact subset_union_left
  rw [Translation.weight,hp.product,Complex.ofReal_re,outside]
  have he : product T s V (V.restrict w) = ∏ z ∈ V, price T s z (w z) :=
    prod_attach V (fun z => price T s z (w z))
  rw [he,← prod_union hd]
  exact prod_subset hs fun z _ hz => by simp [T.off z hz]

theorem cell_integrable (x : ↥V → Word B m) :
    Integrable (cell T s V x) T.base.toMeasure := by
  apply Carrier.Spin.word_integrable (V := V ∪ T.zone)
  intro w y h
  have e : V.restrict w = V.restrict y :=
    funext fun i => h i.val (mem_union_left _ i.property)
  have a : outside T s V w = outside T s V y :=
    prod_congr rfl fun i hi => by rw [h i (mem_union_right _ (mem_sdiff.mp hi).1)]
  rw [cell,cell,e,a]

theorem expose (hp : Positive T s) (g : (↥V → Word B m) → ℝ) :
    expect T.base (fun w => Translation.weight T s w * g (V.restrict w)) =
      ∑ x, exposed T s V x * product T s V x * g x := by
  simp only [exposed,expect,← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => ((cell_integrable x).mul_const _).mul_const _)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp [split_weight hp V w,cell]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
