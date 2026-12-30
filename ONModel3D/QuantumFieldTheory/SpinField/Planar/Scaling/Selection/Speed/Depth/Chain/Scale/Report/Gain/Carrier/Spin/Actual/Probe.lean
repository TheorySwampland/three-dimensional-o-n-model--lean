module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the sample spacing the inner template has its radial state on
the wall of radius R. An outer template measures that state after the
radial flow to the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Recovery.Plane (Realization exists_realization pairing)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Magnetic (info_mono)
open Selection.Network.Height
open Selection.Network.Height.Window (readings ambient inner outer)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val radius_limit)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote remote_mem)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (flow)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {hν : IsFreeBoundaryState betaChi ν} (s : Radial.System Q Δ)

local notation "G₀" => magneticExtension (normalizedKernel Q)

/-- Read an inner template in units of the lattice wall. -/
theorem wallLocal (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) : Annulus.Local R X.val := by
  refine ⟨X.property.1.mono (info_mono fun y hy => ?_) le_rfl,X.property.2.1⟩
  change Interaction.radius (y-0) < c.val at hy
  rw [sub_zero] at hy
  exact hy.trans_le hc

theorem wall_read (hc : c.val ≤ R.val) (hR : R.val ≤ 1) (X : readings (chamber 0 c)) :
    flow G₀ Δ R.val ((wallLocal hc X).read s) = inner s (hc.trans hR) X := by
  have h := (wallLocal hc X).nested s (R := unit) (t := R) (one_mul _).symm hR
  exact h.symm

theorem tracks_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hi : Tendsto i atTop atTop) (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) :
    Tracks hν S s R i
      (fun n => (Window.inside hS (axialUnit hν) (sampleMesh R (i n)) (i n) X).val)
      ((wallLocal hc X).read s) := by
  refine ⟨fun n => (Window.inside hS _ _ _ X).property.1,?_⟩
  intro Ξ _ ρ _ π G q Y hY
  have ht := pairing (Window.coupled (axialUnit hν) q X) Y.strong
  have he : (∫ ξ, (X.val ∘ G) ξ * (⇑Y.magnetic ∘ G) ξ ∂ρ) =
      ⟪(wallLocal hc X).read s,Radial.outward s 0 R ⟨_,hY⟩⟫ := by
    rw [Annulus.Local.read,← Radial.pairing,L2.inner_def]
    have hmeas : AEStronglyMeasurable (fun ω => X.val ω * Y.magnetic ω) (ρ.map G) := by
      rw [q.field.map_eq]
      exact (Window.measurable X).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
    have h := integral_map q.field.measurable.aemeasurable hmeas
    rw [q.field.map_eq] at h
    refine h.symm.trans (integral_congr_ae ?_)
    filter_upwards [(wallLocal hc X).represents s] with ω hω
    rw [hω,Real.inner_apply]
  rw [← he]
  refine ht.congr' ?_
  filter_upwards [hi.eventually_gt_atTop 0] with n hn
  have hr : c.val ≤ (sampleMesh R (i n)).val*i n := by
    rwa [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  rw [Window.inside_val hS _ hr]
  have hm := ((Window.measurable X).comp (q.measurable n)).mul (Y.bounded n).1
  have h := integral_map (q.mesh n).measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := ρ.map (π n)))
  rw [(q.mesh n).map_eq] at h
  exact h.symm

variable {s} {X : ℕ → Ω → ℝ} {z : space Q Δ}

theorem Tracks.outside (h : Tracks hν S s R i X z) (hS : IsRawField S) (hj : Joint Q)
    (hi : Tendsto i atTop atTop) (hR : R.val < 1/4096)
    (hl : Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)))
    (Y : readings (remote 0 unit)) :
    Tendsto (fun n => ∫ σ, (Window.outside hS (axialUnit hν) (sampleMesh R (i n)) Y).val σ *
      X n σ ∂ν.toMeasure) atTop (𝓝 ⟪outer s Y,flow G₀ Δ R.val z⟫) := by
  obtain ⟨ρ,hρ,π,G,q⟩ := exists_realization (ν := ν) hS hl
  have hN : Tendsto (fun n => (sampleMesh R (i n)).val * (↑(2*i n):ℝ)) atTop (𝓝 (2*R.val)) := by
    refine (((radius_limit R).comp hi).const_mul 2).congr fun n => ?_
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    ring
  let U := Window.exterior hS (axialUnit hν) q (by linarith only [hR] : 2*R.val < 1/4) hN Y
  have hR₁ : R.val ≤ 1 := by linarith only [hR]
  have hY : U.magnetic ∈ Radial.exterior s 0 R := by
    refine (remote_mem s ..).mpr ((Window.ambient_reads Q Y).mono (info_mono ?_))
    exact fun y hy => lt_of_le_of_lt hR₁ hy
  have hpair : ⟪z,Radial.outward s 0 R ⟨_,hY⟩⟫ = ⟪outer s Y,flow G₀ Δ R.val z⟫ := by
    rw [← chart_outer s 0 R hj,real_inner_comm (flow G₀ Δ R.val z)]
    have e := Radial.crossed s 0 (r := R) (R := unit) (t := R) (one_mul _).symm hR₁
      ⟨_,chart_inside s 0 R hj z⟩ ⟨_,Window.outer_mem s Y⟩
    rw [chart_inward] at e
    exact e
  rw [← hpair]
  exact (h.limit q U hY).congr fun n => integral_congr_ae (.of_forall fun _ => mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
