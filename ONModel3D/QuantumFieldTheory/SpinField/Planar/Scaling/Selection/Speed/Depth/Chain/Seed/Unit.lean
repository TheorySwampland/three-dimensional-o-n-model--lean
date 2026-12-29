module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Scale

/-! Select a fixed multiple of the probe normalization whose ratio
to the box unit tends to one on the reciprocal mesh visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian
open Meet.Restart (approach boxUnit)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Unit (factor)
open scoped Topology

def scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (d : Spacing) (a : Spacing) : Spacing :=
  ⟨d.val*(probeUnit ν S p a).val,mul_pos d.property (probeUnit ν S p a).property⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2}

def ratio (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (d : Spacing) (L : ℕ) : ℝ :=
  (scale ν S p d (Meet.Restart.mesh L)).val / (boxUnit hν (Meet.Restart.mesh L)).val

theorem law_scale (hS : IsRawField S) (p : RealTest) (d a : Spacing) :
    law ν S (scale ν S p d) a = (law ν S (probeUnit ν S p) a).map (fun ω => d.val • ω) := by
  rw [law_change ν hS (probeUnit ν S p) (scale ν S p d) a]
  simp only [scale,mul_div_cancel_right₀ _ (probeUnit ν S p a).property.ne']

theorem limit_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) :
    ∃ d : Spacing, Tendsto (ratio hν S p d) (approach ν S p μ) (𝓝 1) := by
  obtain ⟨d,hd⟩ := Recovery.Letter.Unit.reference hν hS hp hμ
  have ht : Tendsto id (approach ν S p μ) atTop := tendsto_id.mono_left inf_le_left
  have hw : Tendsto width (approach ν S p μ) atTop :=
    (tendsto_atTop_mono (fun i => show i ≤ width i by unfold width; omega) tendsto_id).comp ht
  have hf := (hd.on_mesh hν hS hp width_pos hw Meet.Restart.along).2
  have hz := (Recovery.Letter.Unit.vanishing.comp ht).eventually (probe_pos hν hS hp)
  have hratio := (tendsto_const_nhds (x := d.val)).div hf d.property.ne'
  rw [div_self d.property.ne'] at hratio
  refine ⟨d,hratio.congr' ?_⟩
  filter_upwards [hz] with n hn
  change 0 < probeNorm ν S p (Meet.Restart.mesh n) at hn
  change d.val / ((boxUnit hν (Meet.Restart.mesh n)).val * probeNorm ν S p (Meet.Restart.mesh n)) =
    (d.val*(probeUnit ν S p (Meet.Restart.mesh n)).val) / (boxUnit hν (Meet.Restart.mesh n)).val
  simp only [probeUnit,dite_eq_left hn,← div_eq_mul_inv,div_div,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
