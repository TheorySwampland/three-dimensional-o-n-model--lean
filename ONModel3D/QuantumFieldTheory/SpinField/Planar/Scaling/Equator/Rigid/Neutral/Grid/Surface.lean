module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Compare

/-! Pass a one-sided comparison on rational pairs of inverse
configurations to all points of the unit-product surface. The
opposite inequality uses the same comparison on the inverse. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian
open QFTInfra.Foundation (Config)
open Stress.Fusion.Charge (signs)
open UniqueCFT.Kelvin (positions positions_twice)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {m : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem surface_of_exact (hm : 0 < m)
    (h : ∀ x : Config 2 (m+m), Exact x → entry Q (positions x) ≤ entry Q x)
    (x : Config 2 (m+m)) (hx : Surface x) : entry Q (positions x) = entry Q x := by
  obtain ⟨y,ht,he⟩ := dense hx ⟨0,by omega⟩
  have ha := normalized_analytic hν hS hp hQ
  have hl := ((Reflect.analytic_channel ha (signs m m) hx.1).continuousAt.tendsto.comp ht)
  have hu := (Reflect.analytic_channel ha (signs m m) hx.inverse.1).continuousAt.tendsto.comp
    ((UniqueCFT.Kelvin.hasFDerivAt_positions hx.away).continuousAt.tendsto.comp ht)
  refine tendsto_nhds_unique_of_eventuallyEq hu hl ?_
  filter_upwards [he] with j hj
  have hi : Exact (positions (y j)) := by
    refine ⟨hj.1.inverse,hj.2.2,?_⟩
    rw [positions_twice]
    exact hj.2.1
  have hv := h _ hi
  rw [positions_twice] at hv
  exact le_antisymm (h _ hj) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
