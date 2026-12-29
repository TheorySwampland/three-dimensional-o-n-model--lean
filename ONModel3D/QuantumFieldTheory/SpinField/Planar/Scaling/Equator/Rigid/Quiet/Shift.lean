module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Action

/-! A sparse heat experiment produces a low reading near a fixed
translate of any given cluster. A finite set of possible translates
works simultaneously along the entire orbit at a given precision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Critical.Interaction Collision Filter NonGaussian Trace Orbit
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {t : Trace.Trial}

private theorem repeated {M : Finset ℕ} {ε : ℝ}
    (h : ∀ᶠ n in atTop, ∃ m ∈ M, (t.band (multiple m n)).heat < ε)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ m ∈ M, ∃ᶠ i in atTop, (t.band (multiple m (k i))).heat < ε := by
  by_contra he
  have hh : ∀ᶠ i in atTop, ∀ m ∈ M, ¬ (t.band (multiple m (k i))).heat < ε := by
    refine (eventually_all_finset M).mpr fun m hm => ?_
    exact not_frequently.mp fun hi => he ⟨m,hm,hi⟩
  obtain ⟨_,⟨m,hm,hi⟩,h'⟩ := ((hk.eventually h).and hh).exists
  exact h' m hm hi

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : t.Sparse) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hs hQ

theorem shift {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ r : ℝ, ∃ s : ℝ, |s - r| ≤ B ∧
      ∀ U ∈ 𝓝 (timeAct p s Q), ∃ᶠ j in atTop, sample ν S p j ∈ U ∧ (t.band j).heat < ε := by
  obtain ⟨M,hM⟩ := hs ε hε
  let d (m : ℕ) := -Real.log (mesh m).val
  obtain ⟨B,hB⟩ := (M.finite_toSet.image (fun m => |d m|)).bddAbove
  refine ⟨B,fun r => ?_⟩
  obtain ⟨k,hk,hl⟩ := realizes hν hS hp (timeAct_mem hν hS hp hQ r)
  obtain ⟨m,hm,hw⟩ := repeated hM hk
  refine ⟨d m + r,by rw [add_sub_cancel_right]; exact hB ⟨m,hm,rfl⟩,?_⟩
  have hv : Vanishing (mesh ∘ k) := vanishing.comp hk
  have ht : Tendsto (fun i => sample ν S p (multiple m (k i))) atTop
      (𝓝 (timeAct p (d m + r) Q)) := by
    rw [timeAct_add hν hS hp hQ]
    simpa only [d, Function.comp_def, timeAct, Selection.Speed.spacing_neg_log,
      sample, mesh_multiple] using! (fixed_mesh hν hS hp hv hl (mesh m)).1
  intro U hU
  refine ((tendsto_multiple m).comp hk).frequently ?_
  exact (hw.and_eventually (ht.eventually_mem hU)).mono fun _ hi => hi.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
