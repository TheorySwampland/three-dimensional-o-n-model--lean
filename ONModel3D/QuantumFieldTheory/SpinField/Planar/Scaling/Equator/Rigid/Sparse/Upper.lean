module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Return

/-! A state-only criterion for primarity at every cluster law. It
compares one positive lattice character and its inversion, with no
lower bound on the discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Collision Filter NonGaussian
open Reflect (Bound Often index visits visits_ne)
open Fuse (Patch)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}

def Upper (ν : State) : Prop := ∃ᶠ m in atTop, Patch m (Bound ν)

theorem of_upper (h : Reflect.Upper ν) : Upper ν := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨x, hx, hz, he, hc⟩ := h m hm
  exact ⟨x, hx, hz, he, mem_of_superset hc subset_closure⟩

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem Upper.returns (h : Upper ν) (hQ : Q ∈ clusterLaws ν S p) : Returns ν S p Q := by
  have := visits_ne hν hS hp hQ
  refine h.mono fun m hm => ?_
  obtain ⟨x, hx, hz, he, hc⟩ := hm
  refine ⟨x, hx, hz, he, mem_of_superset hc (closure_mono ?_)⟩
  intro y hy ε hε
  exact ((show Bound ν y from hy) ε hε).filter_mono
    (show visits ν S p Q ≤ atTop from inf_le_left) |>.frequently

include hg in
theorem upper_iff : Upper ν ↔ Measured ν S p := by
  refine ⟨fun h => (measured_iff hν hS hp).mpr fun Q hQ =>
    ⟨_, (h.returns hν hS hp hQ).primary hg hν hS hp hQ⟩, ?_⟩
  exact fun h => of_upper ((Reflect.upper_iff hg hν hS hp).mpr h)

theorem Upper.primary (h : Upper ν) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S p) :
    Scales Q (index Q) ∧ Conformal (Magnetic.kernel Q) (index Q) ∧
      1/2 < index Q ∧ index Q < 3/4 ∧
      Stress.AllOrders (normalizedLaw Q) (normalizedKernel Q 4) (index Q) := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν ht
  have he := (upper_iff hg hν hS hp).mp h
  exact ((Reflect.test_iff hν hS hp hg).mpr he).primary hν hS hp ht hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
