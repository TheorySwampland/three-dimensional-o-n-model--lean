module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Encode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Thin

/-! The larger annulus is a uniform simulator. Projection followed by
restriction reads only the prescribed sites and keeps the same error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Compression (Grid)

variable {K m : ℕ} {a t : Spacing} {U : Set (Point 2)} {Y : Ramp.Panel}
    {ν : ProbabilityMeasure Ω} {H M B T d : ℝ}
open Gaussian (Table)

/-- Thin the larger uniform experiment without placing any observation
outside the desired support. -/
theorem simulate (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (hM : 0 < M) (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    {q : Table (Coord Y) → ℝ} (hq : Test q 1) :
    ∃ g : Table (Index (radius K a)) → ℝ, Test g 1 ∧
      DependsOn (Gaussian.smooth g) (Set.range (embed hK h)) ∧
      ∀ σ, Gaussian.smooth g
        (signal ν (intensity K M) (radius K a) (moveSpin (origin K a) σ)) =
        Gaussian.smooth q (vector (Recovery.Panel.mass ν a) Y σ) := by
  let w (i : Coord Y) := Real.sqrt (Y.weight i.1.val / Recovery.Panel.mass ν a) /
    White.amplitude ν (intensity K M) (radius K a)
  have hw (i : Coord Y) : w i ^ 2 ≤ 1 := ratio hν hK hM a (hy _ i.1.property)
  obtain ⟨g,hg,he⟩ := White.Predict.thin (embed hK h) hw hq
  refine ⟨g,hg,?_,fun σ => ?_⟩
  · intro v u hv
    rw [he, he]
    exact congrArg (Gaussian.smooth q) (funext fun i =>
      congrArg (w i * ·) (hv _ (Set.mem_range_self i)))
  rw [he]
  refine congrArg (Gaussian.smooth q) (funext fun i => ?_)
  dsimp only [w]
  rw [read_embed, ← mul_assoc, div_mul_cancel₀ _ (amplitude_pos hν hK hM a).ne']
  rfl

theorem retained (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (G : Grid (radius K a) m (Set.range (embed hK h)) H)
    (W : Prediction.Sample U a t B m)
    (hw : ∀ σ, W.signal σ = G.slice (signal ν T (radius K a) (moveSpin (origin K a) σ)))
    {g : Table (Index (radius K a)) → ℝ} (hg : Test g 1)
    (hs : DependsOn (Gaussian.smooth g) (Set.range (embed hK h))) (σ : Ω) :
    W.value White.noise (G.blocks.frame.filtered g) σ =
      Gaussian.smooth g (G.blocks.frame.project (signal ν T (radius K a))
        (moveSpin (origin K a) σ)) := by
  change Gaussian.smooth (G.blocks.frame.filtered g) (W.signal σ) = _
  rw [hw σ, G.blocks.frame.filtered_value hg]
  apply hs
  rintro _ ⟨i,rfl⟩
  exact G.projected (fun _ => rfl) _ i

theorem thin (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (hM : 0 < M) (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    (G : Grid (radius K a) m (Set.range (embed hK h)) H)
    (hf : Gaussian.Fit ν.toMeasure (signal ν (intensity K M) (radius K a))
      (G.blocks.frame.project (signal ν (intensity K M) (radius K a))) d)
    (W : Prediction.Sample U a t B m)
    (hw : ∀ σ, W.signal σ =
      G.slice (signal ν (intensity K M) (radius K a) (moveSpin (origin K a) σ)))
    {q : Table (Coord Y) → ℝ} (hq : Test q 1) :
    ∃ f : Table (Fin m) → ℝ, Test f 1 ∧
      (∫ σ, |Gaussian.smooth q (vector (Recovery.Panel.mass ν a) Y σ) -
        W.value White.noise f σ| ∂ν.toMeasure) ≤ d := by
  obtain ⟨g,hg,hs,he⟩ := simulate hν hK h hM hy hq
  refine ⟨G.blocks.frame.filtered g, G.blocks.frame.filtered_test hg, ?_⟩
  have hm := (White.continuous_signal ν (intensity K M) (radius K a)).measurable
  have hi := Gaussian.integrable_gap (μ := ν.toMeasure) hm
    (G.blocks.frame.measurable_project hm) hg
  have hh : MeasurePreserving (moveSpin (origin K a)) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary _
  have hl := hi.aestronglyMeasurable
  rw [← hh.map_eq] at hl
  have hc := integral_map hh.aemeasurable hl
  rw [hh.map_eq] at hc
  refine le_trans ?_ ((hf 1 zero_le_one g hg).trans_eq (mul_one _))
  rw [Gaussian.mismatch, hc]
  simp_rw [← he, retained hK h G W hw hg hs]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
