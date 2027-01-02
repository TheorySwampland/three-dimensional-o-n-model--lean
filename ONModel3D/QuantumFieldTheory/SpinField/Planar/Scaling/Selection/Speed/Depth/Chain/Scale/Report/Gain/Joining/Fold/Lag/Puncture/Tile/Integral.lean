module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cell
import Mathlib.Tactic.Positivity

/-! Compare two integrable readings on overlapping domains. Use the small difference only on their intersection and the absolute prices only on the two one-sided remainders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open scoped Topology Classical symmDiff

variable {S : Finset Site} {a v R r δ : ℝ} {x y z : Point 2} {i j : Site}

variable {U T : Set (Point 2)} {f g : Point 2 → ℝ} {C : ℝ}

theorem overlap (hU : MeasurableSet U) (hT : MeasurableSet T)
    (ht : MeasureTheory.volume T ≠ ⊤) (hd : MeasureTheory.volume (U ∆ T) ≠ ⊤)
    (hf : IntegrableOn f U) (hg : IntegrableOn g T) (hv : 0 ≤ v)
    (hi : ∀ x ∈ U ∩ T, |f x - g x| ≤ v)
    (hu : ∀ x ∈ U \ T, |f x| ≤ C) (hw : ∀ x ∈ T \ U, |g x| ≤ C) :
    |(∫ x in U, f x) - ∫ x in T, g x| ≤ MeasureTheory.volume.real T * v + MeasureTheory.volume.real (U ∆ T)*C := by
  have hm := hU.symmDiff hT
  let A := T.indicator (fun _ => v)
  let B := (U ∆ T).indicator (fun _ => C)
  have hA : Integrable A := (integrableOn_const ht).integrable_indicator hT
  have hB : Integrable B := (integrableOn_const hd).integrable_indicator hm
  rw [← integral_indicator hU,← integral_indicator hT,
    ← integral_sub (hf.integrable_indicator hU) (hg.integrable_indicator hT),
    ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hA.add hB) (.of_forall fun x => ?_)) ?_
  · by_cases hx : x ∈ U
    · by_cases hy : x ∈ T
      · simpa only [A,B,Pi.add_apply,indicator_of_mem hx,indicator_of_mem hy,Real.norm_eq_abs,
          indicator_of_notMem (show x ∉ U ∆ T by simp [mem_symmDiff,hx,hy]),add_zero] using
          hi x ⟨hx,hy⟩
      simpa [A,B,hx,hy,mem_symmDiff,Real.norm_eq_abs] using hu x ⟨hx,hy⟩
    by_cases hy : x ∈ T
    · simpa [A,B,hx,hy,mem_symmDiff,Real.norm_eq_abs] using
        (hw x ⟨hy,hx⟩).trans (le_add_of_nonneg_left hv)
    simp [A,B,hx,hy,mem_symmDiff]
  simp only [Pi.add_apply]
  rw [integral_add hA hB]
  unfold A B
  rw [integral_indicator hT,integral_indicator hm,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]

def Fits (a : ℝ) (z : Point 2) (S : Finset Site) (T : Set (Point 2)) (v C δ : ℝ) :=
  ∀ f : Site → ℝ, ∀ g : Point 2 → ℝ, IntegrableOn g T →
    (∀ x ∈ tiles a z S ∩ T, |(a^3)⁻¹*f (address a z x) - g x| ≤ v) →
    (∀ x ∈ tiles a z S \ T, |(a^3)⁻¹*f (address a z x)| ≤ C) →
    (∀ x ∈ T \ tiles a z S, |g x| ≤ C) →
    |(∑ i ∈ S, f i) - ∫ x in T, g x| ≤ δ


theorem bound (hR : 0 < R) (h : T ⊆ Metric.closedBall z R) :
    MeasureTheory.volume T ≠ ⊤ ∧ MeasureTheory.volume.real T ≤ Letter.Period.Magnetic.Recovery.Local.Grid.unit * R^3 := by
  have ht : MeasureTheory.volume (Metric.closedBall z R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  refine ⟨ne_top_of_le_ne_top ht (measure_mono h),(measureReal_mono h ht).trans_eq ?_⟩
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,measureReal_def,
    Measure.addHaar_ball _ _ hR.le,hd,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    mul_comm]
  rfl

theorem fits {J : ℝ} (ha : 0 < a) (hT : MeasurableSet T)
    (hR : 0 < R) (ht : T ⊆ Metric.closedBall z R)
    (hv : 0 ≤ v) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hvol : MeasureTheory.volume (tiles a z S ∆ T) ≤ ENNReal.ofReal J)
    (h₁ : Letter.Period.Magnetic.Recovery.Local.Grid.unit * R^3 * v ≤ δ/2) (h₂ : C*J ≤ δ/2) :
    Fits a z S T v C δ := by
  intro f g hg hi hu hw
  obtain ⟨ht₁,ht₂⟩ := bound hR ht
  have hd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have h₃ : MeasureTheory.volume.real (tiles a z S ∆ T) ≤ J :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal hJ)
  rw [sum ha z S f]
  refine (overlap (measurable_tiles ..) hT ht₁ hd
    (integrable ha z S (fun i => (a^3)⁻¹*f i)) hg hv hi hu hw).trans ?_
  rw [mul_comm C J] at h₂
  exact (add_le_add ((mul_le_mul_of_nonneg_right ht₂ hv).trans h₁)
    ((mul_le_mul_of_nonneg_right h₃ hC).trans h₂)).trans_eq (add_halves _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
