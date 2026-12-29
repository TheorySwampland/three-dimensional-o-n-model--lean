module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor

/-! Rounding the physical observation time to a lattice radius costs a vanishing shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)

theorem terminal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {t : ℕ → ℝ} {Q : FieldLaw 2} (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q)) :
    Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (Peak.Wall.terminal (t i))))
      atTop (𝓝 Q) := by
  let m i := Peak.Wall.terminal (t i)
  have hm : Tendsto m atTop atTop := Peak.Wall.tendsto_terminal.comp ht
  have hr : Tendsto (fun j => (m j:ℝ) / Real.exp (t j)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp ht)
  let u i := Real.log (m i) - t i
  have hu : Tendsto u atTop (𝓝 0) := by
    have hv := hr.log one_ne_zero
    rw [Real.log_one] at hv
    refine hv.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hQ : Q ∈ clusterLaws ν S p := ⟨spacing ∘ t,ha,hl⟩
  have hb := Orbit.tendsto_timeAct hν hS hp ht hl hu
  rw [Orbit.timeAct_zero hν hS hp hQ] at hb
  refine hb.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  have he : spacing (t i + u i) = mesh (m i) := by
    apply Subtype.ext
    rw [mesh_val hi]
    simp [u,spacing,Real.exp_neg,Real.exp_log (by positivity : 0 < (m i:ℝ))]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mesh
end
