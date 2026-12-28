module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The same realizing mesh witnesses each successive action. Uniqueness of
a limit on that mesh gives the composition law and the multiplicative
identity for the raw standard deviations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {μ η : FieldLaw 2} {a b : ℕ → Spacing} {u : ℕ → Spacing} {r : Spacing}

theorem act_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (r : Spacing) :
    act p r μ ∈ clusterLaws ν S p := by
  obtain ⟨a, ha, hl⟩ := hμ
  exact ⟨_, mesh_vanishing ha (u := fun _ => r) tendsto_const_nhds,
    (fixed_mesh hν hS hp ha hl r).1⟩

theorem mesh_assoc (r s a : Spacing) :
    Dilation.mesh (Dilation.mesh r s) a = Dilation.mesh r (Dilation.mesh s a) :=
  Subtype.ext (mul_assoc _ _ _)

theorem act_mul (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (r s : Spacing) :
    act p (Dilation.mesh r s) μ = act p r (act p s μ) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a, ha, hl⟩ := hμ
  have hb := mesh_vanishing ha (u := fun _ => s) tendsto_const_nhds
  have ht := (fixed_mesh hν hS hp hb (fixed_mesh hν hS hp ha hl s).1 r).1
  simp_rw [← mesh_assoc] at ht
  exact tendsto_nhds_unique (fixed_mesh hν hS hp ha hl _).1 ht

theorem gain_mul (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (r s : Spacing) :
    gain p (Dilation.mesh r s) μ = gain p r (act p s μ) * gain p s μ := by
  obtain ⟨a, ha, hl⟩ := hμ
  have hb := mesh_vanishing ha (u := fun _ => s) tendsto_const_nhds
  obtain ⟨hls, hrs⟩ := fixed_mesh hν hS hp ha hl s
  have hr := (fixed_mesh hν hS hp hb hls r).2
  refine tendsto_nhds_unique_of_eventuallyEq (fixed_mesh hν hS hp ha hl _).2 (hr.mul hrs) ?_
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hb).eventually (probe_pos hν hS hp)] with j hj
  simp only [mesh_assoc, div_mul_div_cancel₀ hj.ne']

theorem timeAct_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (t : ℝ) :
    timeAct p t μ ∈ clusterLaws ν S p :=
  act_mem hν hS hp hμ _

theorem timeAct_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    timeAct p 0 μ = μ := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a, ha, hl⟩ := hμ
  have he (b : Spacing) : Dilation.mesh (Selection.Speed.spacing 0) b = b := by
    apply Subtype.ext
    simp [Dilation.mesh, Selection.Speed.spacing]
  have ht := (fixed_mesh hν hS hp ha hl (Selection.Speed.spacing 0)).1
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht hl

theorem timeAct_add (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (s t : ℝ) :
    timeAct p (s + t) μ = timeAct p s (timeAct p t μ) := by
  have he : Selection.Speed.spacing (s + t) =
      Dilation.mesh (Selection.Speed.spacing s) (Selection.Speed.spacing t) := by
    apply Subtype.ext
    simp only [Selection.Speed.spacing, Dilation.mesh, neg_add, Real.exp_add]
  rw [timeAct, he]
  exact act_mul hν hS hp hμ _ _

/-- Each time map permutes the actual cluster set, including negative times. -/
theorem timeAct_bijOn (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (t : ℝ) : Set.BijOn (timeAct p t) (clusterLaws ν S p) (clusterLaws ν S p) := by
  have hinv (s : ℝ) (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) :
      timeAct p (-s) (timeAct p s P) = P := by
    rw [← timeAct_add hν hS hp hP, neg_add_cancel, timeAct_zero hν hS hp hP]
  refine ⟨fun _ h => timeAct_mem hν hS hp h t, ?_, ?_⟩
  · intro P hP Q hQ he
    exact (hinv t P hP).symm.trans ((congrArg (timeAct p (-t)) he).trans (hinv t Q hQ))
  · intro P hP
    exact ⟨_, timeAct_mem hν hS hp hP (-t), by simpa only [neg_neg] using hinv (-t) P hP⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
end
