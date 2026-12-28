module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Joint continuity on the cluster set from convergence on moving meshes.
Only visits to a fixed law need a countable basis. The full space of laws
is tested against bounded continuous functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

theorem visit_countablyGenerated (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (μ : FieldLaw 2) :
    (atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)).IsCountablyGenerated := by
  have hc := ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  rw [Selection.visit_eq_of_extract hc]
  · infer_instance
  · exact fun _ _ h => OrderedPhase.fieldLaw_ext_of_coordinates
      (congrArg ProbabilityMeasure.toMeasure h)
  · intro a ha
    have hv : Vanishing a := tendsto_spacing_zero.comp ha
    obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp hv
    exact ⟨k, P, hk, hl.1⟩

/-- A joint limit on all realizing sequences gives continuity of its
value on the cluster set. The multiplier and the realizing law may both vary. -/
theorem continuousOn_of_moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {E : Type*} [TopologicalSpace E] [RegularSpace E]
    {F : Spacing → FieldLaw 2 → E} (G : Spacing → Spacing → E)
    (h : ∀ {a u : ℕ → Spacing} {r : Spacing} {μ : FieldLaw 2}, Vanishing a →
      Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ) →
      Tendsto u atTop (𝓝 r) → Tendsto (fun j => G (u j) (a j)) atTop (𝓝 (F r μ))) :
    ContinuousOn (Function.uncurry F) (Set.univ ×ˢ clusterLaws ν S p) := by
  rintro ⟨r, μ⟩ _
  let L := atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ)
  have : L.IsCountablyGenerated := visit_countablyGenerated hν hS hp μ
  have ht : Tendsto (Function.uncurry G) (𝓝 r ×ˢ L) (𝓝 (F r μ)) := by
    apply tendsto_of_seq_tendsto
    intro z hz
    obtain ⟨ha, hl⟩ := tendsto_inf.mp hz.snd
    have hl' := tendsto_comap_iff.mp hl
    exact h (a := fun j => (z j).2) (tendsto_spacing_zero.comp ha) hl' hz.fst
  refine (closed_nhds_basis (F r μ)).tendsto_right_iff.mpr ?_
  rintro V ⟨hV, hclosed⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp (ht hV)
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_inf_iff_superset.mp hB
  obtain ⟨U, hU, hUJ⟩ := mem_comap.mp hJ
  obtain ⟨U', hu', hopen, hμ⟩ := mem_nhds_iff.mp hU
  have hn : A ×ˢ U' ∈ 𝓝 (r, μ) := prod_mem_nhds hA (hopen.mem_nhds hμ)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with z hz hz'
  obtain ⟨a, ha, hl⟩ := hz.2
  apply hclosed.mem_of_tendsto (h ha hl (tendsto_const_nhds (x := z.1)))
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hI,
    hl.eventually_mem (hopen.mem_nhds hz'.2)] with j hj hk
  exact hAB (a := (z.1, a j)) ⟨hz'.1, hIJ ⟨hj, hUJ (hu' hk)⟩⟩

theorem continuousOn_gain_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ContinuousOn (Function.uncurry (gain p)) (Set.univ ×ˢ clusterLaws ν S p) :=
  continuousOn_of_moving hν hS hp
    (fun r a => probeNorm ν S p (Dilation.mesh r a) / probeNorm ν S p a)
    (fun ha hl hu => (moving_mesh hν hS hp ha hl hu).2)

theorem continuousOn_act_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ContinuousOn (Function.uncurry (act p)) (Set.univ ×ˢ clusterLaws ν S p) := by
  intro x hx
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let J (P : FieldLaw 2) := ∫ ω, f ω ∂P.toMeasure
  have hJ : Continuous J := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact continuousOn_of_moving hν hS hp (F := fun r μ => J (act p r μ))
    (fun r a => J (law ν S (probeUnit ν S p) (Dilation.mesh r a)))
    (fun ha hl hu => (hJ.tendsto _).comp (moving_mesh hν hS hp ha hl hu).1) x hx

theorem continuousOn_gain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (r : Spacing) : ContinuousOn (gain p r) (clusterLaws ν S p) := by
    have hc : Continuous (fun μ : FieldLaw 2 => (r, μ)) := continuous_const.prodMk continuous_id
    have hm : Set.MapsTo (fun μ => (r, μ)) (clusterLaws ν S p) (Set.univ ×ˢ clusterLaws ν S p) :=
      fun _ h => ⟨Set.mem_univ _, h⟩
    have ht := (continuousOn_gain_joint hν hS hp).comp hc.continuousOn hm
    exact ht

theorem continuousOn_act (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (r : Spacing) : ContinuousOn (act p r) (clusterLaws ν S p) := by
    have hc : Continuous (fun μ : FieldLaw 2 => (r, μ)) := continuous_const.prodMk continuous_id
    have hm : Set.MapsTo (fun μ => (r, μ)) (clusterLaws ν S p) (Set.univ ×ˢ clusterLaws ν S p) :=
      fun _ h => ⟨Set.mem_univ _, h⟩
    have ht := (continuousOn_act_joint hν hS hp).comp hc.continuousOn hm
    exact ht

theorem continuousOn_timeAct (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (t : ℝ) : ContinuousOn (timeAct p t) (clusterLaws ν S p) :=
  continuousOn_act hν hS hp _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
