module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Heat.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
import Mathlib.Topology.Compactness.Compact

/-! The moving record at a positive distance from a second region
predicts its bounded tests through one finite alphabet. For a fixed
alphabet the row coefficients then converge along the ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open QFTInfra.Foundation (Point)
open Planar.Recovery (Cut)
open Planar.Recovery.Block (Generates)
open Planar.Recovery.Block.Unit (Moving Near)
open Opening.Block.Distance (One)
open Recovery.Cell (Row read)
open Planar.Recovery.Plane
open Recovery.Plane.Transport (embedded)
open Recovery.Strong.Mesh (field)
open Planar.Recovery.Plane.Arm.Heat (unit_mem)

section

variable {β : ℕ → Band} {S : LatticeFamily} {z a : ℕ → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut}
    {D E : Set (Point 2)} {A A' B : ℕ → Set Site} {δ : ℝ}

theorem transport_one (he : A =ᶠ[atTop] A') (h : One A' B (fun i => XY.freeState (β i)) S z a b) :
    One A B (fun i => XY.freeState (β i)) S z a b := by
  intro d hd
  filter_upwards [h d hd] with j hj
  filter_upwards [hj,he] with i hi hi'
  exact hi'.symm ▸ hi

variable (hS : IsRawField S) (h : Reheat.Realization S β a z μ)
    (hA : Moving D a A) (hb : Generates D μ b)

include hS h hA hb

theorem one (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ y ∈ B i, δ ≤ (a i).val * ‖x-y‖) :
    One A B (fun i => XY.freeState (β i)) S z a b := by
  have ho := hA.rectangular.open_set
  obtain ⟨u,v,e,hw,hu,hv,⟨rfl,he⟩|⟨rfl,he⟩⟩ := hA
  · refine transport_one he (Opening.Block.Distance.inner hS h ho hb hw hu hv hδ
      Set.inter_subset_left (Set.Subset.refl _) ?_)
    filter_upwards [hg,he] with i hi hi'
    exact hi' ▸ hi
  refine transport_one he (Opening.Block.Distance.outer hS h ho hb hw hu hv hδ
    Set.inter_subset_left (Set.Subset.refl _) ?_)
  filter_upwards [hg,he] with i hi hi'
  exact hi' ▸ hi

theorem prediction (hB : Near E a B) (hd : Disjoint (closure D) (closure E)) :
    One A B (fun i => XY.freeState (β i)) S z a b := by
  obtain ⟨δ,hδ,hg⟩ := hA.separated hB hd
  exact one hS h hA hb hδ hg

end

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

include hu in
theorem row_limit {E : Set (Point 2)} {c : ℕ → Cut} (hc : Recovery.Block.Generates E μ c)
    (j : ℕ) (C : ℕ → Row j → ℝ) (hC : ∀ i k, |C i k| ≤ 1)
    {u : ∀ i, Lp ℝ 2 (XY.freeState (β i)).toMeasure}
    (he : ∀ i, ⇑(u i) =ᵐ[(XY.freeState (β i)).toMeasure] C i ∘ read c j ∘ field S (fun _ => z i) (a i)) :
    ∃ x : Lp ℝ 2 μ.toMeasure, Tendsto (fun i => Transport.embed (r.mesh i) (u i)) U
      (𝓝 (Transport.embed r.field x)) := by
  have hk (k : Row j) : ∀ᶠ i in U, C i k ∈ Set.Icc (-1:ℝ) 1 :=
    .of_forall fun i => abs_le.mp (hC i k)
  choose L hL ht using fun k => isCompact_Icc.ultrafilter_le_nhds'
    (U.map (fun i => C i k)) (hk k)
  let V (i : ℕ) := L ∘ read c j ∘ field S (fun _ => z i) (a i)
  let H := L ∘ read c j
  have hV (i : ℕ) : MemLp (V i) 2 (XY.freeState (β i)).toMeasure := unit_mem
    ((measurable_of_finite L).comp ((Recovery.Cell.measurable_read c j).comp (r.measurable i)))
    (fun σ => abs_le.mpr (hL (read c j (field S (fun _ => z i) (a i) σ))))
  have hH : MemLp H 2 μ.toMeasure := unit_mem
    ((measurable_of_finite L).comp (Recovery.Cell.measurable_read c j))
    (fun φ => abs_le.mpr (hL (read c j φ)))
  let x := hH.toLp H
  let v (i : ℕ) := (hV i).toLp (V i)
  have hrow := Recovery.Block.Union.Coupling.row_of_tests
    (F := fun n => field S (fun _ => z n) (a n) ∘ π n)
    (fun i => (r.measurable i).comp (r.mesh i).measurable) r.field.measurable r.field.map_eq
    hc (fun i => r.limit (c i).test) j L
  have hSq : Recovery.Separation.Transfer.Square ρ (fun i => V i ∘ π i) (H ∘ G) :=
    ⟨hH.comp_measurePreserving r.field,fun i => (hV i).comp_measurePreserving (r.mesh i),hrow⟩
  have hv : Tendsto (fun i => Transport.embed (r.mesh i) (v i)) atTop (𝓝 (Transport.embed r.field x)) :=
    (Transport.tendsto_iff (fun i => embedded (r.mesh i) (hV i).coeFn_toLp)
      (embedded r.field hH.coeFn_toLp)).mpr hSq
  let δ (i : ℕ) := ∑ k : Row j, |C i k-L k|
  have hδ : Tendsto δ U (𝓝 0) := by
    have ht' (k : Row j) : Tendsto (fun i => |C i k-L k|) U (𝓝 0) := by
      have h : Tendsto (fun i => C i k) U (𝓝 (L k)) := ht k
      simpa only [sub_self,abs_zero] using (h.sub_const (L k)).abs
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => ht' k)
  refine ⟨x,tendsto_of_tendsto_of_dist (hv.mono_left hu) ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hδ
  rw [(Transport.embed (r.mesh i)).dist_map,dist_eq_norm]
  have hb : ∀ᵐ σ ∂(XY.freeState (β i)).toMeasure, ‖(u i - v i) σ‖ ≤ δ i := by
    filter_upwards [Lp.coeFn_sub (u i) (v i),he i,(hV i).coeFn_toLp] with σ hs hu' hv'
    rw [hs,Pi.sub_apply,hu',hv',Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |C i k-L k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ (read c j (field S (fun _ => z i) (a i) σ)))
  have he := Lp.norm_le_of_ae_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) hb
  rw [norm_sub_rev (v i) (u i)]
  simpa [measureUnivNNReal] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Heat
end
