module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Simulate a nonuniform panel in the translated annulus. The
smoothed test sees only the selected coordinates both before and
after block projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression

open Critical NonGaussian MeasureTheory Filter Matrix
open Stress.Fixed Stress.Fixed.Construction.Displacement.Report
open White (Index signal)
open White.Predict (Coord vector)
open Scaling.Equator.Window
open Gap.Report (Test)
open Gaussian (Table)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Panel (radius mass)
local notation "Ω" => SpinConfiguration 2

variable {a t : Spacing} {Y : Ramp.Panel} {m : ℕ} {H M d C : ℝ}
    {ν : ProbabilityMeasure Ω}

private theorem ratio (hM : 0 < M) {w X : ℝ} (hw : 0 ≤ w) :
    Real.sqrt (w/M) * (Real.sqrt M / Real.sqrt X) = Real.sqrt (w/X) := by
  rw [Real.sqrt_div hw,Real.sqrt_div hw,← mul_div_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hM).ne']

theorem simulate (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (hM : 0 < M) (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    (ν : ProbabilityMeasure Ω) {q : Table (Coord Y) → ℝ} (hq : Test q 1) :
    ∃ g : Table (Index (radius a)) → ℝ, Test g 1 ∧
      DependsOn (Gaussian.smooth g) (Set.range (embed h)) ∧
      ∀ σ, Gaussian.smooth g (signal ν (Real.sqrt M) (radius a) (moveSpin (origin a) σ)) =
        Gaussian.smooth q (vector (mass ν a) Y σ) := by
  let w (i : Coord Y) := Real.sqrt (Y.weight i.1.val / M)
  have hw (i : Coord Y) : w i ^ 2 ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := hy _ i.1.property
    unfold w
    rw [Real.sq_sqrt (div_nonneg h₀ hM.le)]
    exact (div_le_one hM).mpr h₁
  obtain ⟨g,hg,he⟩ := White.Predict.thin (embed h) hw hq
  refine ⟨g,hg,?_,fun σ => ?_⟩
  · intro v u hv
    rw [he,he]
    exact congrArg (Gaussian.smooth q) (funext fun i =>
      congrArg (w i * ·) (hv _ (Set.mem_range_self i)))
  rw [he]
  refine congrArg (Gaussian.smooth q) (funext fun i => ?_)
  rw [read_embed,← mul_assoc]
  exact congrArg (· * (σ i.1.val).val i.2) (ratio hM (X := mass ν a) (hy _ i.1.property).1)

theorem retained (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (G : Grid (radius a) m (Set.range (embed h)) H)
    (W : Prediction.Sample a t C m)
    (hw : ∀ σ, W.signal σ =
      G.slice (signal ν (Real.sqrt M) (radius a) (moveSpin (origin a) σ)))
    {g : Table (Index (radius a)) → ℝ} (hg : Test g 1)
    (hs : DependsOn (Gaussian.smooth g) (Set.range (embed h))) (σ : Ω) :
    W.value White.noise (G.blocks.frame.filtered g) σ =
      Gaussian.smooth g (G.blocks.frame.project (signal ν (Real.sqrt M) (radius a))
        (moveSpin (origin a) σ)) := by
  change Gaussian.smooth (G.blocks.frame.filtered g) (W.signal σ) = _
  rw [hw σ,G.blocks.frame.filtered_value hg]
  apply hs
  rintro _ ⟨i,rfl⟩
  exact G.projected (fun _ => rfl) _ i

theorem thin (hν : IsFreeBoundaryState betaChi ν)
    (h : (Y.support : Set Site) ⊆ location a ⁻¹' cube)
    (hM : 0 < M) (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    (G : Grid (radius a) m (Set.range (embed h)) H)
    (hf : Gaussian.Fit ν.toMeasure (signal ν (Real.sqrt M) (radius a))
      (G.blocks.frame.project (signal ν (Real.sqrt M) (radius a))) d)
    (W : Prediction.Sample a t C m)
    (hw : ∀ σ, W.signal σ =
      G.slice (signal ν (Real.sqrt M) (radius a) (moveSpin (origin a) σ)))
    {q : Table (Coord Y) → ℝ} (hq : Test q 1) :
    ∃ f : Table (Fin m) → ℝ, Test f 1 ∧
      (∫ σ, |Gaussian.smooth q (vector (mass ν a) Y σ) - W.value White.noise f σ|
        ∂ν.toMeasure) ≤ d := by
  obtain ⟨g,hg,hs,he⟩ := simulate h hM hy ν hq
  refine ⟨G.blocks.frame.filtered g,G.blocks.frame.filtered_test hg,?_⟩
  have hs' := (White.continuous_signal ν (Real.sqrt M) (radius a)).measurable
  have hg' := Gaussian.integrable_gap (μ := ν.toMeasure) hs'
    (G.blocks.frame.measurable_project hs') hg
  have hh : MeasurePreserving (moveSpin (origin a)) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary _
  have hi := hg'.aestronglyMeasurable
  rw [← hh.map_eq] at hi
  have hm := integral_map hh.aemeasurable hi
  rw [hh.map_eq] at hm
  refine le_trans ?_ ((hf 1 zero_le_one g hg).trans_eq (mul_one _))
  rw [Gaussian.mismatch,hm]
  simp_rw [← he,retained h G W hw hg hs]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Compression
end
