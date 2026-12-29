module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Nest a fixed number of shells first. The volume tends to infinity
at each spacing. Then all three transverse observables converge on the
same realizing sequence to the normalized cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical NonGaussian MeasureTheory Filter
open Collision (Window UnitFn)
open Probe (transverse zero_window)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {u : ℕ → ℕ} {p : RealTest} {Q : FieldLaw 2} {δ ε : ℝ}

theorem geometric (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hr : Reflected ν u)
    (hδ : 0 < δ) (hε : 0 < ε) :
    let M := Rigid.normalizedLaw Q
    ∃ q : ℕ, 2 ≤ q ∧ ∀ (n : ℕ) {a f g : RealTest}, Window a → Window f → Window g →
      (∀ x, 2 < ‖x‖ → f x = 0) →
      (∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → δ ≤ a x) →
      (∀ x, ‖x‖ ≤ ((1024^n*q : ℕ):ℝ) → g x = 0) →
      transverse M a f g ^ 2 ≤ Shell.loss (1+ε) ^ n *
        transverse M 0 f f * transverse M 0 g g := by
  intro M
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp h.cluster
  let c := Rigid.normalizer Q hu
  let z : UnitFn := Collision.adjust c (probeUnit ν S p)
  have hl : Tendsto (fun j => law ν S (probeUnit ν S p) (mesh (u j))) atTop (𝓝 Q) :=
    h.limit.1.congr fun i => by rw [integer_eq (h.pos i)]
  have ht := h.strict.tendsto_atTop
  have hm := Rigid.normalized_limit hν hS hp (mesh_vanishing.comp ht) hl hu
  have hw := fun j => FirstZero.law_regular hν hS z (mesh (u j))
  obtain ⟨q,hq,K,_,hs⟩ := Floor.plan hν hS hp c h.pos ht hδ hε hr
  refine ⟨q,hq,?_⟩
  intro n a f g ha hf hg hi hb ho
  refine le_of_tendsto_of_tendsto ((Probe.transverse_mesh hm hw ha hf hg).pow 2)
    (((Probe.transverse_mesh hm hw zero_window hf hf).const_mul (Shell.loss (1+ε)^n)).mul
      (Probe.transverse_mesh hm hw zero_window hg hg)) ?_
  filter_upwards [hs n] with j hj
  refine le_of_tendsto_of_tendsto ((Probe.Box.pair_limit hν hS z (mesh (u j)) ha hf hg).pow 2)
    (((Probe.Box.pair_limit hν hS z (mesh (u j)) zero_window hf hf).const_mul
      (Shell.loss (1+ε)^n)).mul (Probe.Box.pair_limit hν hS z (mesh (u j)) zero_window hg hg)) ?_
  filter_upwards [hj.2,eventually_ge_atTop ({0} : Finset Site)] with Ω hΩ hz
  let o : ↥Ω := ⟨0,hz (Finset.mem_singleton_self _)⟩
  exact Shell.sampled z o (h.pos j) hq hj.1 (lt_add_of_pos_right _ hε) hδ hΩ ha hf hg hi hb ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
