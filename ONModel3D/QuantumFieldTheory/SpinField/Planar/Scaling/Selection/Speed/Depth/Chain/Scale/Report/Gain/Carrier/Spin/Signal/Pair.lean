module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Cell
import Mathlib.Tactic.Positivity

/-! Pair the distributed hidden readings with any observation that
converges strongly on the same realization of the coarse field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress Stress.Fixed NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit Measured)
open Selection.Network.Height
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Recovery.Plane (Realization pairing)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recursion.Hop (spot cell)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ a : ℝ} {S : LatticeFamily}
    {R c : Spacing} {p : RealTest} {i : ℕ → ℕ} {m : ℕ} {I : Type} [Fintype I]
    {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {Y : ℕ → Ω → ℝ} {Z : Field 2 → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ)
    (hi : Tendsto i atTop atTop) (hi₀ : ∀ n, 0 < i n)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (sampleMesh unit (width m*i n))) atTop (𝓝 Q))
    (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun n => field S (axialUnit hν) (sampleMesh unit (width m*i n))))
    (hb : ∀ n, IsBoundedObservable (Y n)) (hZ : Measurable Z)
    (h : Square ρ (fun n => Y n ∘ π n) (Z ∘ G))


include hp hw hQ hi hi₀ hl q hb hZ h

theorem cell_pair (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) (b : ↥(box m)) :
    Tendsto (fun n => ∫ σ, (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).val (θ (i n • b.val) σ) * Y n σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (displaced s hc hm X b).val ω * Z ω ∂(normalizedLaw Q).toMeasure)) := by
  have hs := shifted_realization (R := R) hν hS hp hw hQ s hi hi₀ hl b.val q
  have ht := pairing (Window.coupled (axialUnit hν) hs X) h
  have hmeas : AEStronglyMeasurable (fun ω => (displaced s hc hm X b).val ω * Z ω) (ρ.map G) :=
    ((Window.measurable (displaced s hc hm X b)).mul hZ).aestronglyMeasurable
  have h₁ := integral_map q.field.measurable.aemeasurable hmeas
  rw [q.field.map_eq] at h₁
  rw [h₁]
  refine ht.congr fun n => ?_
  have hr : c.val ≤ (sampleMesh R (i n)).val*i n := by
    rwa [sampleMesh_val R (hi₀ n),div_mul_cancel₀ _ (Nat.cast_pos.mpr (hi₀ n)).ne']
  have hm₁ := (shift_bounded (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).property.1
    (i n • b.val)).mul (hb n)
  have h₂ := integral_map (q.mesh n).measurable.aemeasurable
    (hm₁.1.aestronglyMeasurable (μ := ρ.map (π n)))
  rw [(q.mesh n).map_eq] at h₂
  rw [Window.inside_val hS _ hr] at h₂ ⊢
  exact h₂.symm

theorem block_pair (hZb : ∀ ω, |Z ω| ≤ 1) (hc : c.val ≤ R.val) (hm : 8 ≤ width m)
    (X : readings (chamber 0 c)) :
    Tendsto (fun n => ∫ σ, spread (grid (i n) m) ((Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).val) σ * Y n σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, (block s hc hm X).val ω * Z ω ∂(normalizedLaw Q).toMeasure)) := by
  have ht := (tendsto_finsetSum univ fun b _ =>
    cell_pair hν hS hp hw hQ s hi hi₀ hl q hb hZ h hc hm X b).const_mul ((box m).card:ℝ)⁻¹
  have hzi : MemLp Z 2 (normalizedLaw Q).toMeasure := MemLp.of_bound
    hZ.aestronglyMeasurable 1 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hZb ω))
  have hh (b : ↥(box m)) : Integrable (fun ω => (displaced s hc hm X b).val ω * Z ω)
      (normalizedLaw Q).toMeasure :=
    (Window.ambient_lp Q (displaced s hc hm X b)).integrable_mul hzi
  have h₁ (ω) : (block s hc hm X).val ω = ((box m).card:ℝ)⁻¹ *
      ∑ b, (displaced s hc hm X b).val ω := by
    simp only [block,Submodule.coe_smul_of_tower,Submodule.coe_sum,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  simp_rw [h₁,mul_assoc,sum_mul]
  rw [integral_const_mul,integral_finsetSum _ fun b _ => hh b]
  refine ht.congr fun n => ?_
  have h₂ (σ) : spread (grid (i n) m) ((Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).val) σ =
      ((box m).card:ℝ)⁻¹ * ∑ b : ↥(box m), (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).val (θ (i n • b.val) σ) := by
    rw [spread_grid (hi₀ n),gather,← sum_attach (box m)]
    rfl
  simp_rw [h₂,mul_assoc,sum_mul]
  rw [integral_const_mul]
  refine congrArg (_ * ·) (integral_finsetSum _ fun b _ => ?_).symm
  exact ((shift_bounded (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).property.1 (i n • b.val)).mul (hb n)).integrable ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
