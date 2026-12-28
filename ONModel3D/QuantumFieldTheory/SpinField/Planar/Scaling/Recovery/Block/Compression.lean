module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-! Reduce compact white prediction to finitely many magnetic
readings on the same set along a vanishing sequence of meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {D : Set (Point 2)} {a : ℕ → Spacing}
    {A : ℕ → Set Site} {Tests : ℕ → (Ω → ℝ) → Prop}
    {z : Spacing → Spacing} {η L B : ℝ}


theorem approximation (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hp : White.Price ν) (hw : White.Weak ν) (hr : White.Rows ν)
    (hB : 0 < B) (hb : ∀ᶠ t : Spacing in atBot,
      Critical.amplitude ν (meshRadius t) ≤ B * t.val ^ 3 * (z t).val)
    (hs : Noisy ν D a A Tests) : Prediction.Approximation ν D z a A Tests := by
  intro d hd
  obtain ⟨U,M,hu,hD,hM,hY⟩ := hs _ (half_pos hd)
  obtain ⟨m,C,hC,hW⟩ := uniform hν hp hw hr hu hM (half_pos hd) hB
  refine ⟨U,m,C,White.noise,hu,hD,hC,White.noise_ac,?_⟩
  have ht := Ratio.tendsto_atBot_of_vanishing ha
  filter_upwards [ht.eventually hb, ht.eventually hW, hY] with i hi hw' hy
  obtain ⟨Y,hy₀,hy₁,hy₂⟩ := hy
  obtain ⟨W,_,hf⟩ := hw' _ hi Y hy₀ hy₁
  intro F hF
  obtain ⟨Z,q,hZ,hp',hq,hq'⟩ := hy₂ F hF
  obtain ⟨f,hf',he⟩ := hf q hq
  have hg := (Gaussian.smooth_test hq).comp
    (White.Predict.continuous_vector (Recovery.Panel.mass ν (a i)) Y).measurable
  refine ⟨Z,W,f,hZ,hp',hf',?_⟩
  exact (Recovery.Prediction.triangle (hZ.integrable ν.toMeasure) (hg.integrable ν.toMeasure)
    ((W.test (noise := White.noise) hf').integrable ν.toMeasure)).trans
      ((add_le_add hq' he).trans_eq (add_halves d))

/-- Both the noisy panel and its finite magnetic approximation stay
in the same compact subset of the observation region. -/
theorem of_regular (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) (3/2+η) L n)
    (hB : 0 < B) (hb : ∀ᶠ t : Spacing in atBot,
      Critical.amplitude ν (meshRadius t) ≤ B * t.val ^ 3 * (z t).val)
    (hs : Noisy ν D a A Tests) : Prediction.Approximation ν D z a A Tests :=
  approximation hν ha (White.price hν hη hL hg) (White.weak hν hη hL hg)
    (White.rows_of_regular hν hη hL hg) hB hb hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
