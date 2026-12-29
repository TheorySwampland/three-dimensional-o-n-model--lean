module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Thin

/-! Translate a panel into the annulus and thin each report separately.
The projected report is evaluated on the original sites. Translation
invariance applies to the law at the chosen row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Length.Return (Active)
open Planar.Recovery (location)
open Planar.Recovery.Block.Prediction (Sample)
open Planar.Recovery.Block.Compression (radius width origin embed coeff intensity read_embed
  radius_pos encode retained)
open Stress.Fixed.Construction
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

/-- There is no contribution from the extra sites of the annulus. -/
theorem sample (hν : Active ν) (hT : 0 < T) (hH : 0 < H)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (hu : (Y.support : Set Site) ⊆ location a ⁻¹' U) (t : Spacing)
    (hb : Critical.amplitude ν (meshRadius a) ≤ B * a.val ^ 3 * t.val)
    (G : Grid (radius K a) m (Set.range (embed hK h)) H) :
    ∃ W : Sample U a t (T * Real.sqrt (27*H) * B) m, W.sites = Y.support ∧
      ∀ σ, W.signal σ = G.slice (signal ν T (radius K a) (moveSpin (origin K a) σ)) := by
  have hw (j : Fin m) (x : Site) (hx : x ∈ Y.support) :
      |coeff ν T hK h G j x| ≤ T * Real.sqrt (27*H) * B * a.val ^ 3 * t.val := by
    rw [coeff, dite_eq_left hx]
    refine (scale_bound hν (radius_pos hK a) hT hH (G.bound _ _)).trans ?_
    rw [show T * Real.sqrt (27*H) / Fold.scale ν (3 * radius K a) =
      T * Real.sqrt (27*H) * (1 / Fold.scale ν (3 * radius K a)) by ring]
    exact (mul_le_mul_of_nonneg_left ((scale hν hK a).trans hb)
      (by positivity : 0 ≤ T * Real.sqrt (27*H))).trans_eq (by ring)
  exact ⟨⟨Y.support,hu,coeff ν T hK h G,G.color,hw⟩, rfl, fun σ => funext (encode ν T hK h G σ)⟩

/-- Thin the larger uniform experiment without placing any observation
outside the desired support. -/
theorem simulate (hν : Active ν)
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

theorem thin (hν : Active ν)
    (hK : 0 < K) (h : Y.support ⊆ box (width K a))
    (hM : 0 < M) (hy : ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M)
    (G : Grid (radius K a) m (Set.range (embed hK h)) H)
    (hf : Gaussian.Fit ν.toMeasure (signal ν (intensity K M) (radius K a))
      (G.blocks.frame.project (signal ν (intensity K M) (radius K a))) d)
    (W : Sample U a t B m)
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
    hν.regular.reflection.stationary _
  have hl := hi.aestronglyMeasurable
  rw [← hh.map_eq] at hl
  have hc := integral_map hh.aemeasurable hl
  rw [hh.map_eq] at hc
  refine le_trans ?_ ((hf 1 zero_le_one g hg).trans_eq (mul_one _))
  rw [Gaussian.mismatch, hc]
  simp_rw [← he, retained hK h G W hw hg hs]
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
