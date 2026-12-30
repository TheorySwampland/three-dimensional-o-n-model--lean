module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Predict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! A finite output prediction defines a local vector. Moment bounds
for two predictions survive the translation of their observation windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype X]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {k m n N r s : ℕ} {p : Law (Word X N)} {p' : Law (Word X n)} {b : X → A}
    {F H : Word X N → ℝ} {f g : Word X n → ℝ}
    {ε M B D ρ : ℝ} {v z : Site}

def predictor (p : Law (Word X N)) (b : X → A) (hq : ∀ S x, 0 < entries q S x)
    (F : Word X N → ℝ) : Hilbert q :=
  (Hilbert.tests q).expand (box N) (poster p (table q hq (box N)) (terminal b) F)

theorem prediction_fixed (p : Law (Word X N)) (b : X → A) (hq : ∀ S x, 0 < entries q S x)
    (F : Word X N → ℝ) : FixedOn hq N (predictor p b hq F) := fixed_expand hq _

theorem Image.prediction (h : Image p (table q hq (box N)) (terminal b))
    (hk : 0 < k) (hf : Moment p k M F) :
    NormLE q k M (predictor p b hq F) := (h.post hf hk).expand hk

theorem Image.align (h : Image p (table q hq (box N)) (terminal b))
    (h' : Image p' (table q hq (box n)) (terminal b))
    (hh : Homogeneous q) (hw : StatisticalMechanics.move z (box n) ⊆ box N) (hk : 0 < k)
    (he : Moment p k M (fun x => Balance.expect p (terminal b) F x - Balance.expect p' (terminal b) f (crop hw x))) :
    NormLE q k M (predictor p b hq F - translate hh z (predictor p' b hq f)) := by
  rw [predictor,predictor,← expand_crop hh hw,(Hilbert.tests q).expand_sub]
  refine Moment.expand (hp := hq) ?_ hk
  rw [← h.moment]
  simp only [Pi.sub_apply,Function.comp_apply]
  simp only [h.expect,h'.expect] at he
  exact he

theorem Image.prediction_sub (h : Image p (table q hq (box N)) (terminal b))
    (F H : Word X N → ℝ) :
    predictor p b hq (fun x => F x - H x) = predictor p b hq F - predictor p b hq H := by
  rw [predictor,predictor,predictor,(Hilbert.tests q).expand_sub]
  refine congrArg ((Hilbert.tests q).expand (box N)) (funext fun y => ?_)
  obtain ⟨x,rfl⟩ := h.surj y
  rw [Pi.sub_apply,← h.expect,← h.expect,← h.expect,expect_sub]

theorem Image.prediction_sum {I : Type} (h : Image p (table q hq (box N)) (terminal b))
    (t : Finset I) (F : I → Word X N → ℝ) :
    predictor p b hq (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, predictor p b hq (F i) := by
  have he : poster p (table q hq (box N)) (terminal b) (fun x => ∑ i ∈ t, F i x) =
      ∑ i ∈ t, poster p (table q hq (box N)) (terminal b) (F i) := by
    funext y
    obtain ⟨x,rfl⟩ := h.surj y
    simp only [Finset.sum_apply,← h.expect,expect_sum]
  simp only [predictor,he,← Meet.Correction.expand_apply,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
