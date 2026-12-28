module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White

/-! Reduce the information estimate for a white panel of any size
to uniformly many genuine magnetic readings in the original cube.
The proof uses the annular price and covariance row bounds for the
free XY law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open Recovery.Panel (radius mass)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {z : Spacing → Spacing} {B : ℝ}

theorem approximation (hν : IsFreeBoundaryState betaChi ν)
    (hp : White.Price ν) (hw : White.Weak ν) (hr : White.Rows ν)
    (hB : 0 < B) (hb : ∀ᶠ a : Spacing in atBot,
      1 / Fold.scale ν (3 * radius a) ≤ B * a.val ^ 3 * (z a).val)
    (hs : Recovery.Panel.Noisy ν) : Prediction.Approximation ν z := by
  intro d hd
  obtain ⟨M,hM,hY⟩ := hs _ (half_pos hd)
  have hT := Real.sqrt_pos.mpr hM
  obtain ⟨m,H,hH,hG⟩ := fit hp hw hr hT (half_pos hd)
  refine ⟨m,Real.sqrt M * Real.sqrt (27*H) * B,White.noise,by positivity,White.noise_ac,?_⟩
  filter_upwards [hb,hY,radius_grows.eventually hG] with a ha hy hg
  obtain ⟨Y,h,hc,he⟩ := hy
  obtain ⟨G,hg'⟩ := hg (Set.range (embed h))
  obtain ⟨W,hW⟩ := sample hν hT hH (z a) ha h G
  intro F hf hd'
  obtain ⟨Z,q,hZ,hp',hq,hq'⟩ := he F hf hd'
  obtain ⟨f,hf',he'⟩ := thin hν h hM hc G hg' W hW hq
  have ht := (Gaussian.smooth_test hq).comp
    (White.Predict.continuous_vector (mass ν a) Y).measurable
  refine ⟨Z,W,f,hZ,hp',hf',?_⟩
  exact (Prediction.triangle (hZ.integrable ν.toMeasure) (ht.integrable ν.toMeasure)
    ((W.test (noise := White.noise) hf').integrable ν.toMeasure)).trans
      ((add_le_add hq' he').trans_eq (add_halves d))

theorem of_regular (hν : IsFreeBoundaryState betaChi ν) {η L : ℝ} (hη : 0 < η)
    (hL : 0 < L) (hg : ∀ n, Charge.Regular (boxSum ν) (3/2+η) L n)
    (hB : 0 < B) (hb : ∀ᶠ a : Spacing in atBot,
      1 / Fold.scale ν (3 * radius a) ≤ B * a.val ^ 3 * (z a).val)
    (hs : Recovery.Layer.Shield ν) : Prediction.Approximation ν z :=
  approximation hν (White.price hν hη hL hg) (White.weak hν hη hL hg)
    (White.rows_of_regular hν hη hL hg) hB hb (Recovery.Panel.noisy hν hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
