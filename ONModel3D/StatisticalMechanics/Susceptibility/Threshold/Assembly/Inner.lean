module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Trajectory
public import Mathlib.Order.Filter.Curry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed

/-! Realize the prescribed inner law while preserving a frequent predicate
on the depth and row. The logarithmic offset is converted back to an
integer mesh only on rows where the depth fits below the peak. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open QuantumFieldTheory.SpinField Filter
open Critical Planar.Scaling
open NonGaussian (betaChi)
open Selection.Speed (spacing)
open Uniqueness (Realizes)
open Projection (State mesh mesh_pos mesh_inner mesh_late)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {ρ τ : ℝ} {s n : ℕ → ℕ} {i k : ℕ}

private theorem inner_spacing (hs : 0 < s i) (hk : k ≤ n i) :
    spacing (Real.log (mesh s n i) + -offset k) =
      reciprocal (mesh s (fun j => n j - k) i) (mesh_pos hs) := by
  have hp : 0 < mesh s (fun j => n j - k) i := mesh_pos hs
  rw [← mesh_inner (i := i) (n := n) s hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (Nat.cast_pos.mpr hp).ne',offset,
    add_comm (Real.log ((2:ℝ)^k)),add_assoc,add_neg_cancel,add_zero,reciprocal_spacing hp]

theorem Trajectory.extract (T : Trajectory ν hS f ρ τ) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) {P : ℕ × ℕ → Prop} (hP : ∃ᶠ q in atTop.curry atTop, P q) :
    ∃ q : ℕ → ℕ × ℕ, (∀ i, P (q i)) ∧ Tendsto (fun i => (q i).2) atTop atTop ∧
      Tendsto (fun i => T.n (q i).2 - T.k (q i).1) atTop atTop ∧
      Realizes ν S f (fun i => mesh T.s (fun l => T.n l - T.k (q i).1) (q i).2) T.inner := by
  let u := fun j => -offset (T.k j)
  obtain ⟨J,hJ,ht,_⟩ := Orbit.two_tracks hν hS hf
    (log_late T.grow T.n) (log_limit T.realizes) u u
  have good (l : ℕ) : ∀ᶠ q : ℕ × ℕ in atTop.curry atTop,
      l ≤ q.1 ∧ l ≤ q.2 ∧ q.1 ≤ J q.2 ∧ l + T.k q.1 ≤ T.n q.2 := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [eventually_ge_atTop l] with j hj
    filter_upwards [eventually_ge_atTop l,hJ.eventually_ge_atTop j,
      T.peak.scale.eventually_ge_atTop (l + T.k j)] with i hi hji hn
    exact ⟨hj,hi,hji,hn⟩
  choose q hq using fun l => (hP.and_eventually (good l)).exists
  have hj : Tendsto (fun l => (q l).1) atTop atTop :=
    tendsto_atTop_mono (fun l => (hq l).2.1) tendsto_id
  have hi : Tendsto (fun l => (q l).2) atTop atTop :=
    tendsto_atTop_mono (fun l => (hq l).2.2.1) tendsto_id
  have hn : Tendsto (fun l => T.n (q l).2 - T.k (q l).1) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_sub_of_add_le (hq l).2.2.2.2) tendsto_id
  have hl := ht.follow (fun l => (q l).2) (fun l => (q l).1) hi
    (.of_forall fun l => (hq l).2.2.2.1) T.inner (T.backward.comp hj)
  let m l := mesh T.s (fun j => T.n j - T.k (q l).1) (q l).2
  have hp (l : ℕ) : 0 < m l := mesh_pos (T.pos _)
  have hm : Tendsto m atTop atTop :=
    mesh_late (T.grow.comp hi) (fun l => T.n (q l).2 - T.k (q l).1)
  have he : Tendsto (fun l => law ν S (probeUnit ν S f) (reciprocal (m l) (hp l)))
      atTop (𝓝 T.inner) := by
    refine hl.congr fun l => ?_
    have hk : T.k (q l).1 ≤ T.n (q l).2 :=
      (Nat.le_add_left ..).trans (hq l).2.2.2.2
    exact congrArg (law ν S (probeUnit ν S f))
      (inner_spacing (n := T.n) (i := (q l).2) (T.pos _) hk)
  obtain ⟨v,hv,h⟩ := Orbit.realize_subseq hν hS hf hp hm he
  exact ⟨q ∘ v,fun l => (hq (v l)).1,hi.comp hv.tendsto_atTop,hn.comp hv.tendsto_atTop,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
