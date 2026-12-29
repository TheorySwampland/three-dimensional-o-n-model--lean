module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Reading

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Letter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Thermal.Exclusion.Wall.Prediction (Pin)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {l : ℕ} {H : ℝ} {B : Observable}

private theorem pin_projected (hν : IsFreeBoundaryState betaChi ν)
    (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l)
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) :
    (∫ σ, |gibbsAverage (box (l-1)) B σ| ∂ν.toMeasure) ≤ H * Gain.projected l B := by
  let R := reference l
  let W := gibbsAverage (box (l-1)) B
  let F : Observable := fun σ => |W σ|
  have hlR : l ≤ R := by unfold R reference width; omega
  have hR : 1 ≤ R := hl.trans hlR
  have hc : Continuous F := (Recovery.Layer.Match.continuous_wall betaChi _ hB).abs
  have hf : IsBoundedObservable F := .of_continuous hc
  have hw : DependsOn W (box R : Set Site) :=
    (wall_dependsOn hl hB.measurable hloc).mono
      (Finset.coe_subset.mpr (Finset.sdiff_subset.trans (Cut.box_subset hlR)))
  have hs : DependsOn F (box R : Set Site) := fun _ _ he => congrArg abs (hw he)
  have hz : Apart (fun _ : Fin 1 => 0) R := fun i j h => (h (Subsingleton.elim i j)).elim
  have he := (WallGate.wall_bound hν hH hR (haw R hR) hz).estimate hν hR hz
    (X := fun _ => F) (fun _ => hf) (fun _ => hs)
  have horigin (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  have hb : (∫ σ, F σ ∂ν.toMeasure) ≤ H * prediction F R := by
    simpa only [boxWord, Fin.prod_univ_one, horigin, pow_one] using (le_abs_self _).trans he
  have hp : prediction F R ≤ Gain.projected l B := by
    simpa only [F, W, R, abs_abs, Gain.projected] using
      prediction_le_integral hR hf.1 (hf.integrable (freeCube R))
  exact hb.trans (mul_le_mul_of_nonneg_left hp hH.le)

/-- The infinite-volume version of the child scalar estimate.
An exterior factor of size at most one leaves only the child wall cost. -/
theorem terminal_scalar_exterior (hν : IsFreeBoundaryState betaChi ν)
    (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l) (i : Site)
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) {F : Observable}
    (hF : Continuous F) (hs : DependsOn F ((Block.tile 0 l i : Set Site)ᶜ))
    (hf : ∀ σ, |F σ| ≤ 1) :
    |∫ σ, F σ * B (StatisticalMechanics.shift (Block.center 0 l i) σ) ∂ν.toMeasure| ≤
      H * Gain.projected l B := by
  let c := Block.center 0 l i
  let W := gibbsAverage (box (l-1)) B
  have hW : Continuous W := Recovery.Layer.Match.continuous_wall betaChi _ hB
  rw [← exterior hν l i hB hF hs]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ σ, |W (StatisticalMechanics.shift c σ)| ∂ν.toMeasure := by
      refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
        ((hW.comp (continuous_shift c)).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (.of_forall fun σ => ?_)
      change |F σ * W (StatisticalMechanics.shift c σ)| ≤ |W (StatisticalMechanics.shift c σ)|
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf σ)
    _ = ∫ σ, |W σ| ∂ν.toMeasure := by
      have ht := integral_translate c ν hW.abs
      rw [(translationInvariant_iff ν).mp (NonGaussian.Threshold.reflected hν).1.stationary c] at ht
      exact ht.symm
    _ ≤ _ := pin_projected hν hH haw hl hB hloc

theorem terminal_scalar {A : Type} [Fintype A] {N : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hH : 0 < H) (haw : Pin H) (hl : 1 ≤ l)
    {P : Sensor A 0 l} (hp : ∀ i a, Continuous (fun σ => (P.read σ i).mass a))
    (hB : Continuous B) (hloc : DependsOn B (box l : Set Site)) (v : Word A N) (j : ↥(box N)) :
    |∫ σ, tail P v j σ * B (StatisticalMechanics.shift (Block.center 0 l j.val) σ)
      ∂ν.toMeasure| ≤ H * Gain.projected l B :=
  terminal_scalar_exterior hν hH haw hl j.val hB hloc (tail_continuous hp v j)
    (tail_outside P v j) (tail_bound P v j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Projection
end
