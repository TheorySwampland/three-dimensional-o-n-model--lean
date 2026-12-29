module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Coupling.Row
import Mathlib.Topology.Compactness.Compact

/-! Uniformly bounded coefficients on a fixed magnetic alphabet have
a common ultrafilter limit, also after coupling and plane projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat

open Critical Scaling MeasureTheory Filter StatisticalMechanics
open QFTInfra.Foundation (Point)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane (Realization project)
open NonGaussian (betaChi)
open Recovery.Cell (Row read)
open Recovery.Plane.Transport (embed embedded tendsto_iff)
open Recovery.Strong.Mesh (field)
open Scaling.Equator.Loop.Time.Light.Ultra (vector)
open UniqueCFT.Entropy.Kosaki (complexVector)
open scoped Topology

theorem unit_mem {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsFiniteMeasure μ]
    {f : Ω' → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

theorem unit_norm {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {f : Ω' → ℝ} (hf : MemLp f 2 μ) (hb : ∀ x, |f x| ≤ 1) : ‖hf.toLp f‖ ≤ 1 := by
  have h := Lp.norm_le_of_ae_bound zero_le_one
    (hf.coeFn_toLp.mono fun x hx => by rw [hx,Real.norm_eq_abs]; exact hb x)
  simpa [measureUnivNNReal] using h

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hu in
theorem row_limit {E : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates E μ c)
    (j : ℕ) (C : ℕ → Row j → ℝ) (hC : ∀ i k, |C i k| ≤ 1)
    {u : ℕ → Lp ℝ 2 ν.toMeasure}
    (he : ∀ i, ⇑(u i) =ᵐ[ν.toMeasure] C i ∘ read c j ∘ field S z (a i)) :
    ∃ x : Lp ℝ 2 μ.toMeasure, Tendsto (fun i => embed (r.mesh i) (u i)) U
      (𝓝 (embed r.field x)) := by
  have hk (k : Row j) : ∀ᶠ i in U, C i k ∈ Set.Icc (-1:ℝ) 1 :=
    .of_forall fun i => abs_le.mp (hC i k)
  choose L hL ht using fun k => isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun i => C i k)) (hk k)
  let V (i : ℕ) := L ∘ read c j ∘ field S z (a i)
  let H := L ∘ read c j
  have hV (i : ℕ) : MemLp (V i) 2 ν.toMeasure := unit_mem
    ((measurable_of_finite L).comp ((Recovery.Cell.measurable_read c j).comp (r.measurable i)))
    (fun σ => abs_le.mpr (hL (read c j (field S z (a i) σ))))
  have hH : MemLp H 2 μ.toMeasure := unit_mem
    ((measurable_of_finite L).comp (Recovery.Cell.measurable_read c j))
    (fun φ => abs_le.mpr (hL (read c j φ)))
  let x := hH.toLp H
  let v (i : ℕ) := (hV i).toLp (V i)
  have hrow := Recovery.Block.Union.Coupling.row_of_tests
    (F := fun n => field S z (a n) ∘ π n)
    (fun i => (r.measurable i).comp (r.mesh i).measurable) r.field.measurable r.field.map_eq
    hc (fun i => r.limit (c i).test) j L
  have hSq : Recovery.Separation.Transfer.Square ρ (fun i => V i ∘ π i) (H ∘ G) :=
    ⟨hH.comp_measurePreserving r.field,fun i => (hV i).comp_measurePreserving (r.mesh i),hrow⟩
  have hv : Tendsto (fun i => embed (r.mesh i) (v i)) atTop (𝓝 (embed r.field x)) :=
    (tendsto_iff (fun i => embedded (r.mesh i) (hV i).coeFn_toLp)
      (embedded r.field hH.coeFn_toLp)).mpr hSq
  let δ (i : ℕ) := ∑ k : Row j, |C i k-L k|
  have hδ : Tendsto δ U (𝓝 0) := by
    have ht' (k : Row j) : Tendsto (fun i => |C i k-L k|) U (𝓝 0) := by
      have h : Tendsto (fun i => C i k) U (𝓝 (L k)) := ht k
      simpa only [sub_self,abs_zero] using (h.sub_const (L k)).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => ht' k)
  refine ⟨x,tendsto_of_tendsto_of_dist (hv.mono_left hu) ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hδ
  rw [(embed (r.mesh i)).dist_map,dist_eq_norm]
  have hb : ∀ᵐ σ ∂ν.toMeasure, ‖(u i - v i) σ‖ ≤ δ i := by
    filter_upwards [Lp.coeFn_sub (u i) (v i),he i,(hV i).coeFn_toLp] with σ hs hu' hv'
    rw [hs,Pi.sub_apply,hu',hv',Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |C i k-L k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ (read c j (field S z (a i) σ)))
  have he := Lp.norm_le_of_ae_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb
  rw [norm_sub_rev (v i) (u i)]
  simpa [measureUnivNNReal] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Heat
end
