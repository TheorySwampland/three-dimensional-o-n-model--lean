module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Descend

/-! The asymmetric order determines the normalized separated
kernels of all visible clusters. At this stage the absolute axial
amplitudes may still be different, and contact terms are allowed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (sites_lattice index channel injective near analytic_channel plus minus count bijective)
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions)
open Stress.Fusion.Charge (signs)
open Sparse (Agree Compare)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {m : ℕ} {x : Config 2 (m+m)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line P 1) (hv : 0 < line Q 1) (h : Sparse.Comparison ν)

include hν hS hp hP hQ hu hv h

theorem ordered (hc : x ∈ closure {y | Compare ν y})
    (hi : Function.Injective x) (hz : Away x) :
    channel (normalizedKernel P) (signs m m) x ≤ channel (normalizedKernel Q) (signs m m) x := by
  have he := order_closure hν (samples hν hS hp hu hP) (samples hν hS hp hv hQ)
    (normalized_analytic hν hS hp hP) (normalized_analytic hν hS hp hQ) hc hi hz
  have hw : 0 < FirstZero.Ball.weight (index P) x :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hz i)) _
  apply le_of_mul_le_mul_left _ hw
  rw [← inversion hν hS hp hP hu h (show Even (m+m) from ⟨m, rfl⟩) (signs m m) x hi hz]
  exact he

theorem canonical (ht : Fuse.Patch m (Compare ν)) {r s : ℕ} (hr : r = m) (hs : s = m)
    {y : Config 2 (r+s)} (hi : Function.Injective y) :
    channel (normalizedKernel P) (signs r s) y = channel (normalizedKernel Q) (signs r s) y := by
  subst r s
  let U := {z : Config 2 (m+m) | Function.Injective z}
  have ha : AnalyticOnNhd ℝ (channel (normalizedKernel P) (signs m m)) U :=
    fun _ hz => analytic_channel (normalized_analytic hν hS hp hP) _ hz
  have hb : AnalyticOnNhd ℝ (channel (normalizedKernel Q) (signs m m)) U :=
    fun _ hz => analytic_channel (normalized_analytic hν hS hp hQ) _ hz
  obtain ⟨z, hz, hw, _, hc⟩ := ht
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (UniqueCFT.isPreconnected_distinct_config _) hz ?_ hi
  filter_upwards [hc, near hw, (UniqueCFT.isOpen_distinct_config _).eventually_mem hz]
    with w hw₁ hw₂ hw₃
  exact le_antisymm (ordered hν hS hp hP hQ hu hv h hw₁ hw₃ hw₂)
    (ordered hν hS hp hQ hP hv hu h hw₁ hw₃ hw₂)

theorem agree (ht : Fuse.Patch m (Compare ν)) :
    Agree (normalizedKernel P) (normalizedKernel Q) (m+m) := by
  obtain ⟨_, _, ha⟩ := samples hν hS hp hu hP
  obtain ⟨_, _, hb⟩ := samples hν hS hp hv hQ
  have hw := sites_lattice ν
  intro l x hx
  rw [ha.expand hν hw l hx, hb.expand hν hw l hx]
  refine Finset.sum_congr rfl fun b _ => congrArg (_ * ·) ?_
  by_cases he : (plus b).length = (minus b).length
  · have hm := count b
    rw [ha.sort hν hw b hx, hb.sort hν hw b hx]
    exact canonical hν hS hp hP hQ hu hv h ht (by omega) (by omega) (hx.comp (bijective b).1)
  rw [ha.unbalanced hν hw he hx, hb.unbalanced hν hw he hx]

theorem even (m : ℕ) : Agree (normalizedKernel P) (normalizedKernel Q) (m+m) := by
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  obtain ⟨_, ha, hm⟩ := (h.and_eventually (eventually_ge_atTop m)).exists
  exact Sparse.descend hr hk ht hl (normalized_axis hν hS hp hP hu)
    (normalized_axis hν hS hp hQ hv) hm (agree hν hS hp hP hQ hu hv h ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
