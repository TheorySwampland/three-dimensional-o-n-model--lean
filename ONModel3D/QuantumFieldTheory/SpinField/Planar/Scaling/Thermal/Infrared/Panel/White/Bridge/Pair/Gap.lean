module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair.Residual
import Mathlib.Tactic.Linarith

/-! Evaluate the variational inequality at one quarter of the signed discrepancy.
Centering the other probe lets the same bounded predictor work for every test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair

open MeasureTheory Filter
open Stress.Fixed.Gap.Report (Test)

open Equator.Window.Ramp.Dual
open Coupling
open Finset

variable {ι Ω Y : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] [MeasurableSpace Y] [DecidableEq ι]
    {R : Agreement ι Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A B C : Finset ι} {F Z : Ω → ℝ}

theorem square (w : Refresh R P B Y) (hp : Bounded R P Q)
    (ha : A ⊆ C) (hi : Disjoint C B)
    (hf : Test F 1) (hu : Uses R B F)
    (hz : Test Z 1) (hv : Uses R C Z) {r : ℝ} (hr : |r| ≤ 2)
    (he : ∀ v : Ω → ℝ, Test v 1 → Uses R A v →
      (∫ x, Z x * F x ∂Q) - (∫ x, Z x * v x ∂Q) = r/2) :
    r^2 ≤ 16 * (cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C - cost R P Q (A ∪ B)) := by
  by_contra! h
  let t := r/4
  have ht : |t| ≤ 1 := by
    rw [show t = r/4 by rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have hlt : cost R P Q (A ∪ B) -
      (r^2/16 - (cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C - cost R P Q (A ∪ B))) <
      cost R P Q (A ∪ B) := by linarith
  obtain ⟨_,⟨u,hU,rfl⟩,hb⟩ := exists_lt_of_lt_csSup (values_nonempty R P Q (A ∪ B)) hlt
  have hd := w.deviation hp hU hu hv ha hi hf.1 hf.2 hz.1 hz.2 ht
  have hw : Test (w.predict u F) 1 :=
    ⟨w.measurable_predict _ hf.1,w.predict_bound _ hf.1 hf.2⟩
  rw [he _ hw (w.prediction_uses hU hu)] at hd
  dsimp only [t] at hd
  linarith only [hb,hd]

theorem decision (w : Refresh R P B Y)
    (hp : Bounded R P Q) (ha : A ⊆ C) (hi : Disjoint C B)
    (hm : m ≤ m₀)
    (hu : ∀ g : Ω → ℝ, Measurable[m] g → Uses R A g)
    (hv : ∀ g : Ω → ℝ, Measurable g → Uses R A g → Measurable[m] g)
    (hf : Test F 1) (hF : Uses R B F) :
    ∃ q : Ω → ℝ, Test q 1 ∧ Uses R A q ∧ ∀ Z : Ω → ℝ, Test Z 1 → Uses R C Z →
      ((∫ x, Z x * F x ∂Q) - (∫ x, Z x * q x ∂Q))^2 ≤
        16 * (cost R P Q (C ∪ B) + cost R P Q A - cost R P Q C - cost R P Q (A ∪ B)) := by
  obtain ⟨q,hq,hqm,he⟩ := center (Q := Q) hm hf
  refine ⟨q,hq,hu _ hqm,fun Z hz hZ => ?_⟩
  obtain ⟨g,hg,hgm,hr⟩ := residual hm hf hz hq hqm he
  have hbc : Uses R C (fun x => (Z x - g x)/2) := by
    intro x y hy
    dsimp only
    rw [hZ x y hy,((hu _ hgm).mono ha) x y hy]
  apply square w hp ha hi hf hF (half_test hz hg) hbc
  · have h₁ := (hz.mul hf).mean Q
    have h₂ := (hz.mul hq).mean Q
    exact (abs_sub ..).trans (by linarith only [h₁,h₂])
  exact fun v h ht => hr v h (hv _ h.1 ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair
