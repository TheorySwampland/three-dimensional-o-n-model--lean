module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar

/-! After selection the scale factors are known at the level of
separated entries. Rescaling the two tuples in opposite directions
then recovers the inversion weight on every separated configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (channel injective away near sites_lattice Local)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open UniqueCFT.Tube (ordered_nonempty ordered_injective ordered_open)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {m n : ℕ} {x : Config 2 (m+m)} {d r : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hu : 0 < line Q 1) (hs : Scales Q d)

include hν hS hp hQ hu hs

theorem entry_scale (hi : Function.Injective x) (hr : 0 < r) :
    entry Q (r • x) = r ^ (-((m+m:ℕ):ℝ) * d) * entry Q x := by
  obtain ⟨_, _, hR, hk⟩ := normalized_reconstruction hν hS hp hQ hu
  have hh := FirstZero.Ball.similar hR hk (normalized_scales hs hu)
  unfold entry channel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have he : normalizedKernel Q (m+m) l (r • x) =
      r ^ (-((m+m:ℕ):ℝ) * d) * normalizedKernel Q (m+m) l x := by
    simpa only [Matrix.one_mulVec, add_zero] using! hh _ l x hi 1 0 r (by simp) hr
  rw [he, mul_left_comm]

theorem Joint.inversion (h : Joint ν S p m) (hi : Function.Injective x) (hz : Away x) :
    entry Q (positions x) = FirstZero.Ball.weight d x * entry Q x := by
  obtain ⟨r, hr, hx⟩ := exists_scale hi hz
  have he := h.mirror hν hS hp hQ hu hx
  rw [inverse_scale hr, entry_scale hν hS hp hQ hu hs (injective hi) (inv_pos.mpr hr),
    entry_scale hν hS hp hQ hu hs hi hr, Real.inv_rpow hr.le] at he
  rw [weight_scale hr hx d, sq, mul_assoc, ← he,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hr _).ne']

theorem Joint.patch (h : Joint ν S p m) : Local d (channel (normalizedKernel Q) (signs m m)) := by
  obtain ⟨z, hz⟩ := ordered_nonempty (m+m)
  have hc : Away z := fun i e => (hz i).1.ne' (congrFun e 0)
  refine ⟨z, ordered_injective hz, hc, ?_⟩
  filter_upwards [(ordered_open _).eventually_mem hz, near hc] with y hy hy'
  exact h.inversion hν hS hp hQ hu hs (ordered_injective hy) hy'

theorem Family.inverts (h : Family ν S p) (hn : Even n) : Fuse.Inverts (normalizedKernel Q) d n := by
  have ha := Visible.samples hν hS hp hu hQ
  have hk := normalized_analytic hν hS hp hQ
  refine Fuse.inverts_of_sparse (ha.bounded hν) hk (Visible.normalized_singular hν hS hp hQ hu) ?_ hn
  obtain ⟨u, _, ht⟩ := ha
  have ht' : Reflect.Along (Reflect.sites ν) (fun _ => d) u (normalizedKernel Q) d :=
    ⟨tendsto_const_nhds, ht.2⟩
  exact h.mono fun _ hc => Fuse.inverts hν (sites_lattice ν) ht' hk (hc.patch hν hS hp hQ hu hs)

theorem Compare.inversion (h : Compare ν m) (hi : Function.Injective x) (hz : Away x) :
    entry Q (positions x) = FirstZero.Ball.weight d x * entry Q x :=
  (h.joint hν hS hp).inversion hν hS hp hQ hu hs hi hz

theorem Compare.patch (h : Compare ν m) : Local d (channel (normalizedKernel Q) (signs m m)) :=
  (h.joint hν hS hp).patch hν hS hp hQ hu hs

theorem Test.inverts (h : Test ν) (hn : Even n) : Fuse.Inverts (normalizedKernel Q) d n :=
  (h.family hν hS hp).inverts hν hS hp hQ hu hs hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
