module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Limit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Cylinder limits of the fixed report identify the probe law
within a closed neighborhood of the chosen cluster. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby

open Critical Filter MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {P : ℕ → Prop}

/-- An eventual property on odd meshes persists at the approach
to every law in a closed neighborhood of the original target. -/
theorem approach_region (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : ∀ᶠ L' in Meet.Restart.approach ν S p Q, P L') :
    ∃ V : Set (FieldLaw 2), IsClosed V ∧ V ∈ 𝓝 Q ∧
      ∀ μ ∈ V, ∀ᶠ L' in Meet.Restart.approach ν S p μ, P L' := by
  let Y (n : ℕ) := law ν S (probeUnit ν S p) (Meet.Restart.mesh n)
  let π (R : FieldLaw 2) := R.map (OrderedPhase.fieldCoordinates (N := 2))
  have hc : Continuous π :=
    ProbabilityMeasure.continuous_map (OrderedPhase.continuous_fieldCoordinates (N := 2))
  have hi : Function.Injective π := fun _ _ h =>
    OrderedPhase.fieldLaw_ext_of_coordinates (congrArg ProbabilityMeasure.toMeasure h)
  have he : Meet.Restart.approach ν S p Q = atTop ⊓ comap (π ∘ Y) (𝓝 (π Q)) := by
    refine visit_eq_of_extract hc hi ?_
    intro a ha
    obtain ⟨k,μ,hk,hμ,_⟩ := probe_extract hν hS hp (Meet.Restart.mesh_limit.comp ha)
    exact ⟨k,μ,hk,hμ.1⟩
  rw [he] at ha
  obtain ⟨s,hs,t,ht,hst⟩ := eventually_inf.mp ha
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp ht
  obtain ⟨O,hOU,hO,hQ⟩ := mem_nhds_iff.mp hU
  obtain ⟨W,hW,hclosed,hWO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hQ)
  refine ⟨π ⁻¹' W,hclosed.preimage hc,(hc.tendsto Q).eventually_mem hW,?_⟩
  intro μ hμ
  have hy : Tendsto Y (Meet.Restart.approach ν S p μ) (𝓝 μ) := Meet.Restart.along
  filter_upwards [mem_inf_of_left hs,
    ((hc.tendsto μ).comp hy).eventually_mem (hO.mem_nhds (hWO hμ))] with n hn hπ
  exact hst n ⟨hn,hsub (hOU hπ)⟩

variable {m L : ℕ} {A V : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [NormedAddCommGroup V]
    {z : ℕ → V} {o : V} {v : ℕ → Letters A} {q : Letters A}

theorem identifies (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hm : 0 < m) (hmove : Tendsto (fun n => n+1) (axis ν S p Q m L) (axis ν S p Q m L))
    (ha : ∀ᶠ L' in Meet.Restart.approach ν S p Q, P L')
    (hcol : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → Tendsto (z ∘ a) atTop (𝓝 o) →
      ∀ B x, Tendsto (fun i => entries (v (a i)) B x) atTop (𝓝 (entries q B x)))
    (hlim : ∀ μ ∈ clusterLaws ν S p, (∀ᶠ L' in Meet.Restart.approach ν S p μ, P L') →
      ∃ q' : Letters A, (∀ B x, Tendsto (fun n => entries (v n) B x)
        (axis ν S p μ m L) (𝓝 (entries q' B x))) ∧ (q' = q → μ = Q)) :
    Cap.Identifies ν S p Q (Real.log (width L)) (Real.log (width m)) z o := by
  let a₀ := mesh (Real.log (width L)) (Real.log (width m))
  let Y (n : ℕ) := law ν S (probeUnit ν S p) (a₀ n)
  have hmsh : Vanishing a₀ := vanishing_mesh _ (log_width hm)
  obtain ⟨O,hclosed,hO,hregion⟩ := approach_region hν hS hp ha
  have hnear : ∀ᶠ n in axis ν S p Q m L, Y n ∈ O :=
    (show Tendsto Y (axis ν S p Q m L) (𝓝 Q) from
      tendsto_iff_comap.mpr inf_le_right).eventually_mem hO
  refine ⟨fun n => Y n ∈ O,hnear.and (hmove.eventually hnear),?_⟩
  intro a ha haO haz
  change Tendsto (Y ∘ a) atTop (𝓝 Q)
  refine tendsto_of_subseq_tendsto fun b hb => ?_
  obtain ⟨k,μ,hk,hμ,_⟩ := probe_extract hν hS hp (hmsh.comp (ha.comp hb))
  let c := a ∘ b ∘ k
  have htail := hb.comp hk.tendsto_atTop
  have hc : Tendsto c atTop atTop := ha.comp htail
  have hY : Tendsto (Y ∘ c) atTop (𝓝 μ) := hμ.1
  have hμO : μ ∈ O := hclosed.mem_of_tendsto hY (htail.eventually haO)
  have hcl : μ ∈ clusterLaws ν S p := ⟨a₀ ∘ c,hmsh.comp hc,hY⟩
  have hv : Tendsto c atTop (axis ν S p μ m L) :=
    tendsto_inf.mpr ⟨hc,tendsto_comap_iff.mpr hY⟩
  obtain ⟨q',hq',hidentify⟩ := hlim μ hcl (hregion μ hμO)
  have hq : q' = q := entries_injective (funext fun B => funext fun x =>
    tendsto_nhds_unique ((hq' B x).comp hv) (hcol c hc (haz.comp htail) B x))
  exact ⟨k,(hidentify hq) ▸ hY⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby
end
