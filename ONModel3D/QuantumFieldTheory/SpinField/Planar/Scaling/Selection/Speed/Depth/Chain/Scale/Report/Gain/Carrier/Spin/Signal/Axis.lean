module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Connect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit

/-! Moving the starting level by a fixed number of steps, or
scaling its mesh by a fixed factor, preserves the cluster limit.
The recorded coefficient matrices therefore converge on the axis. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw axialUnit Measured)
open Selection.Network.Height.Window (readings synth inner outer)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open ContinuousLinearMap (adjoint)
open scoped Topology Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ r : ℝ} {p : RealTest} {S : LatticeFamily}
    {m L : ℕ} {R c : Spacing} {I : Type} [Fintype I]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : Radial.System Q Δ) (hm : 1 ≤ m)

local notation "t₀" => Real.log (width L)
local notation "u₀" => Real.log (width m)

include hν hS hp hm in
theorem axis_countable : (axis ν S p Q m L).IsCountablyGenerated :=
  probe_visit_countablyGenerated hν hS hp (vanishing_mesh t₀ (log_width hm)) Q

theorem axis_width (hm : 1 ≤ m) (L : ℕ) :
    Tendsto (fun n => width (Chain.radius m L n)) (axis ν S p Q m L) atTop :=
  (tendsto_atTop_mono (fun i => show Chain.radius m L i ≤ width (Chain.radius m L i)
    by unfold width; omega) (radius_top hm L)).mono_left inf_le_left

include hν hS hp hQ s hm

theorem axis_step (k : ℕ) : Tendsto (fun n => n+k) (axis ν S p Q m L) (axis ν S p Q m L) := by
  have h := fixed_move hν hS hp hQ (Meet.Restart.scales s.covariance) (log_width hm) t₀ (k:ℤ)
  refine h.congr fun n => ?_
  unfold Depth.move
  omega

theorem axis_sample (R : Spacing) {j : ℕ → ℕ} (hj : Tendsto j atTop (axis ν S p Q m L)) :
    Tendsto (fun n => law ν S (probeUnit ν S p)
      (sampleMesh R (width (Chain.radius m L (j n))))) atTop (𝓝 Q) := by
  obtain ⟨ht,hj'⟩ := tendsto_inf.mp hj
  have ht' : Tendsto (fun i => Speed.time t₀ u₀ (j i)) atTop atTop :=
    (tendsto_time t₀ (log_width hm)).comp ht
  have hY := tendsto_comap_iff.mp hj'
  have hv := Equator.Orbit.tendsto_timeAct hν hS hp ht' hY
    (tendsto_const_nhds (x := -Real.log R.val))
  rw [show Equator.Orbit.timeAct p (-Real.log R.val) Q = Q from
    Equator.Orbit.act_eq_of_scales hν hS hp hQ (Meet.Restart.scales s.covariance) _] at hv
  refine hv.congr fun n => congrArg (law ν S (probeUnit ν S p)) (Subtype.ext ?_)
  have hh : Real.exp (-(Speed.time t₀ u₀ (j n))) =
      (width (Chain.radius m L (j n)) : ℝ)⁻¹ := congrArg Subtype.val (physical m L (j n))
  change Real.exp (-(Speed.time t₀ u₀ (j n) + -Real.log R.val)) = _
  rw [neg_add_rev,neg_neg,Real.exp_add,Real.exp_log R.property,hh,
    sampleMesh_val R (width_pos _),div_eq_mul_inv]

theorem axis_sequence (R : Spacing) {a i : ℕ → ℕ}
    (ha : Tendsto (fun n => a n + i n) atTop (axis ν S p Q m L)) :
    WallSequence ν S p Q R m (fun n => mesh m L (a n)) i := by
  refine ⟨fun n => mesh_steps hm L _,(axis_width hm L).comp ha,?_⟩
  intro k
  have ht := (axis_step hν hS hp hQ s hm k).comp ha
  refine (axis_sample hν hS hp hQ s hm R ht).congr fun n => ?_
  simp only [Function.comp_apply,mesh,add_assoc]

omit hν hS hp hQ s hm in
private theorem pair_limit {X σ : Type*} [TopologicalSpace X]
    {l : Filter σ} {G : Filter ℕ} [G.IsCountablyGenerated] {a i : σ → ℕ}
    (ha : Tendsto (fun n => a n+i n) l G) (f : ℕ → ℕ → X) {x : X}
    (hf : ∀ a i : ℕ → ℕ, Tendsto (fun n => a n+i n) atTop G →
      Tendsto (fun n => f (a n) (i n)) atTop (𝓝 x)) :
    Tendsto (fun n => f (a n) (i n)) l (𝓝 x) := by
  let B := fun p : ℕ × ℕ => p.1+p.2
  have hv : Tendsto (fun p : ℕ × ℕ => f p.1 p.2) (comap B G) (𝓝 x) := by
    apply tendsto_of_seq_tendsto
    intro z hz
    have ht := tendsto_comap_iff.mp hz
    exact hf (fun n => (z n).1) (fun n => (z n).2) ht
  have h : Tendsto (fun n => (a n,i n)) l (comap B G) := tendsto_comap_iff.mpr ha
  exact hv.comp h

variable [FiniteDimensional ℝ (low Q Δ r)]

theorem axis_kernel (hw : Measured ν S p) (hj : Joint Q)
    (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) (hm' : 8 ≤ width m)
    (hR : R.val < 1/4096) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (e : OrthonormalBasis I ℝ (low Q Δ r)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit))
    (hclose : ‖(adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc₁ ∘ F))-1‖ ≤ 1/4)
    {σ : Type*} {l : Filter σ} {a i : σ → ℕ}
    (ha : Tendsto (fun n => a n + i n) l (axis ν S p Q m L)) (x : I) (k : ℕ) :
    Tendsto (fun n => kernelAt m (mesh m L (a n)) (rawAt hν hS R e F ∘ mesh m L (a n))
      (coefAt hν hS R e F Y ∘ mesh m L (a n)) (i n) (Pi.single x 1) k) l
      (𝓝 (fixedMatrix s hj ho hm' hc e F Y k (Pi.single x 1))) := by
  have := axis_countable (Q := Q) (L := L) hν hS hp hm
  refine pair_limit ha (fun a i => kernelAt m (mesh m L a) (rawAt hν hS R e F ∘ mesh m L a)
    (coefAt hν hS R e F Y ∘ mesh m L a) i (Pi.single x 1) k) ?_
  intro a i hz
  have hs := axis_sequence hν hS hp hQ s hm R (L := L) (a := a) (i := i) hz
  rw [fixedMatrix_single]
  refine (hs.kernel hν hS hp hw hQ s hj ho hm' hR hc hc₁ e F Y hclose x k).congr fun n => ?_
  exact (rawAt_kernel hν hS R e F Y m (mesh m L (a n)) (i n) (Pi.single x 1)
    hm' (mesh_steps hm L (a n)) k).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
