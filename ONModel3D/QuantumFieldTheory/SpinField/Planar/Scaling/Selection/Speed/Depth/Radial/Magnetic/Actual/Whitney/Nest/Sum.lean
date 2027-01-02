module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Radius

/-! Collect a full finite response on the large panel with one budget for the marked or bounded test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open MeasureTheory NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Chain.Scale.Report.Gain.Carrier.Tier (duo)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

open Update.Clip (order reach)

omit [Nonempty A] in
theorem Test.cost {F : Word A (combine s m) → ℝ} {i : ℕ}
    (hF : Test q m s r (order d k) δ D F) (hr : Update.Clip.reach d*r ≤ s) (hi : i ∈ range (d+1)) :
    Test q m s (Update.Ring.start i s) (input i k) δ D F := by
  refine hF.mono ?_ ((le_sup (f := fun i => input i k) hi).trans (le_max_right ..))
    le_rfl le_rfl
  exact (Nat.le_div_iff_mul_le (span_pos i)).mpr
    ((Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right _ (le_sup (f := span) hi)).trans hr))

def localValue (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (d : ℕ) (H : Layers A) (F : Word A (combine s m) → ℝ) :=
  ∑ i ∈ range (d+1), Update.vary hc hq s i (fun _ => H) F

omit [Nonempty A] in
theorem sum_values {M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) {h : s ≤ N} {F : Word A (combine s m) → ℝ}
    (he : ∀ i ∈ range (d+1), Moment (table z hz (box N)) k M
      (fun x => PowerSeries.coeff i (response hc hq h H V F x) -
        Update.vary hc hq s i (fun _ => H + V) F (extract h x))) :
    Moment (table z hz (box N)) k (((d+1:ℕ):ℝ)*M)
      (fun x => WordJet.read d (response hc hq h H V F x) -
        localValue hc hq d (H+V) F (extract h x)) := by
  have ht := Moment.sum (range (d+1)) hk hM he
  rw [card_range] at ht
  refine ht.dom fun x => le_of_eq (congrArg abs ?_)
  rw [sum_sub_distrib,localValue,Finset.sum_apply,WordJet.read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
