module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialCluster
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMoment

/-! Clustering of two compactly supported polynomial readings in a
field limit. Both the support radius and the norm of the translated
second block are independent of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {R : ℕ → Scale} {μ : FieldLaw N} {n m : ℕ}

theorem spatialShift_append (u : Point 2) (f : Fin n → SpinTest N)
    (g : Fin m → SpinTest N) :
    Fin.append (fun i => spatialShift u (f i)) (fun j => spatialShift u (g j)) =
      fun i => spatialShift u (Fin.append f g i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

theorem spatial_cluster_bound (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hr : IsReflectionPositiveState ν.toMeasure)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (f : Fin n → SpinTest N) (g : Fin m → SpinTest N)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ i x, f i x ≠ 0 → ‖x‖ ≤ L)
    (hg : ∀ j x, g j x ≠ 0 → ‖x‖ ≤ L) (u : Point 2) (hu : 8 * (L + 3) ≤ ‖u‖) :
    |mixedMoment μ (Fin.append f (fun j => spatialShift (-u) (g j))) -
      mixedMoment μ f * mixedMoment μ g| ≤ 600 * (L + 3) / ‖u‖ *
      Real.sqrt (mixedMoment μ (Fin.append f f) * mixedMoment μ (Fin.append g g)) := by
  have h := spatialCluster_limit hr hR hl f g hL hf hg u hu
  dsimp only at h
  rw [spatialShift_append,mixedMoment_spatialShift he hβ hv hR hl (-u) g,
    mixedMoment_spatialShift he hβ hv hR hl (-u) (Fin.append g g)] at h
  exact h

theorem spatial_cluster (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) (hr : IsReflectionPositiveState ν.toMeasure)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun j => ν.map (fluctuation v (R j))) μ)
    (f : Fin n → SpinTest N) (g : Fin m → SpinTest N)
    (hf : ∀ i, HasCompactSupport (⇑(f i))) (hg : ∀ j, HasCompactSupport (⇑(g j))) :
    Tendsto (fun u : Point 2 => mixedMoment μ
      (Fin.append f (fun j => spatialShift (-u) (g j)))) (cocompact (Point 2))
        (𝓝 (mixedMoment μ f * mixedMoment μ g)) := by
  have hc : IsCompact ((⋃ i, tsupport ⇑(f i)) ∪ (⋃ j, tsupport ⇑(g j))) :=
    (isCompact_iUnion hf).union (isCompact_iUnion hg)
  obtain ⟨L,hL,hb⟩ := hc.isBounded.exists_pos_norm_le
  have hf' (i) (x) (hx : f i x ≠ 0) : ‖x‖ ≤ L :=
    hb x (.inl (Set.mem_iUnion.mpr ⟨i,subset_tsupport _ hx⟩))
  have hg' (j) (x) (hx : g j x ≠ 0) : ‖x‖ ≤ L :=
    hb x (.inr (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ hx⟩))
  have hn : Tendsto (fun u : Point 2 => ‖u‖) (cocompact (Point 2)) atTop :=
    tendsto_norm_cocompact_atTop
  let C := Real.sqrt (mixedMoment μ (Fin.append f f) * mixedMoment μ (Fin.append g g))
  have ht := ((tendsto_const_nhds (x := 600*(L+3))).div_atTop hn).mul_const C
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hn.eventually (eventually_ge_atTop (8*(L+3)))] with u hu
  rw [Real.norm_eq_abs]
  exact spatial_cluster_bound he hβ hv hr hR hl f g hL.le hf' hg' u hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
