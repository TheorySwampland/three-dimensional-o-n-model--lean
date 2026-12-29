module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Exact change of magnetic windows and the weak limit of their bounded pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading

variable {S : LatticeFamily}

open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
open StatisticalMechanics.PhaseDiagram
open scoped BoundedContinuousFunction

private theorem place (Δ : ℝ) (r : Spacing) (i : Fin 2) (f : RealTest) :
    componentTest (N := 2) i (placeTest Δ r 0 f) =
      r.val ^ (Δ - 3) • Dilation.pull ⟨r.val⁻¹, inv_pos.mpr r.property⟩ (componentTest i f) := by
  apply SchwartzMap.ext
  intro x
  change placeTest Δ r 0 f x • EuclideanSpace.single i (1 : ℝ) =
    r.val ^ (Δ - 3) • (f (r.val⁻¹ • x) • EuclideanSpace.single i (1 : ℝ))
  rw [placeTest_apply, sub_zero, smul_smul]
  rfl

theorem sample_scale (hS : IsRawField S) (a z : Spacing) {X : Reading}
    (_hx : X.compact) (Δ : ℝ) (r : Spacing) :
    sample hS (scaledMesh r a) (scaledUnit Δ r z) X =
      sample hS a z (X.shrink Δ r) := by
  ext σ
  apply congrArg X.rule
  funext i
  have he : scaledMesh r a = Dilation.mesh ⟨r.val⁻¹, inv_pos.mpr r.property⟩ a :=
    Subtype.ext (div_eq_inv_mul _ _)
  change Real.sqrt 2 * ((scaledUnit Δ r z).val * S (scaledMesh r a) σ
      (componentTest (X.color i) (X.test i))) =
    Real.sqrt 2 * (z.val * S a σ
      (componentTest (X.color i) (placeTest Δ r 0 (X.test i))))
  rw [place, map_smul, smul_eq_mul, he, Dilation.raw hS]
  simp only [scaledUnit, inv_pow, Real.rpow_sub r.property, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

variable {a z : ℕ → Spacing} {b : ℕ → Length.Band} {Q : FieldLaw 2}

theorem sample_limit (h : Reheat.Realization S b a z Q) (hS : IsRawField S) {X Y : Reading}
    (hx : ∀ ω, |X.apply ω| ≤ 1) (hy : ∀ ω, |Y.apply ω| ≤ 1) :
    Tendsto (fun i => Infrared.pairing (XY.freeState (b i))
      (sample hS (a i) (z i) X) (sample hS (a i) (z i) Y))
      atTop (𝓝 (Reading.pair (Q.map (fun ω => Real.sqrt 2 • ω)) X Y)) := by
  let G : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => X.apply ω * Y.apply ω) (X.continuous_apply.mul Y.continuous_apply) 1 fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx ω)).trans (hy ω)
  have hl := fieldLimit_map_smul h.field (tendsto_const_nhds (x := Real.sqrt 2))
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl.1 G).congr fun i => ?_
  rw [ProbabilityMeasure.toMeasure_map, integral_map (continuous_const_smul _).aemeasurable
    G.continuous.aestronglyMeasurable, law, ProbabilityMeasure.toMeasure_map]
  exact integral_map ((lattice_scaled hS (fun _ => z i)) (a i)).1.aemeasurable
    (G.continuous.comp (continuous_const_smul (Real.sqrt 2))).aestronglyMeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
