module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Shape.Tests
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Relative

/-! The proportionality of the charge tables on the product-one
locus extends by translation. The reference configuration can be
chosen after both clusters have been given. Its nonzero reading
follows from clustering and the normalization at one fixed pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Reflect (channel sites sites_eq)
open Thermal.Reheat.Sparse (Tracks Patch Read)
open UniqueCFT.Tube (ordered_nonempty ordered_injective)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {m : ℕ} {x y : Config 2 (m+m)}

private theorem tracks (hν : IsFreeBoundaryState betaChi ν) (ha : Visible.Samples ν P) :
    ∃ A, Tracks A (normalizedKernel P) := by
  obtain ⟨u, _, hu⟩ := ha
  refine ⟨sites ν ∘ u, Eventually.of_forall fun i => ⟨ν, _, _, ?_, sites_eq ν (u i)⟩, hu.2⟩
  exact ⟨betaChi, ⟨betaChi_pos, le_rfl⟩, StatisticalMechanics.free_unique hν free_at_chi⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line P 1) (hv : 0 < line Q 1) (h : Joint ν S p m)

include hν hS hp hP hu

theorem shift (hx : Function.Injective x) (b : Point 2) :
    entry P (fun i => x i + b) = entry P x := by
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  unfold entry channel
  refine Finset.sum_congr rfl fun l _ => congrArg (_ * ·) ?_
  simpa only [Matrix.one_mulVec] using Projection.rigid hr hk l hx (Q := 1) (by simp) b

include hQ hv h

theorem Joint.all (hx : Function.Injective x) (hy : Function.Injective y) :
    entry P x * entry Q y = entry P y * entry Q x := by
  obtain ⟨a, ha⟩ := translate hx
  obtain ⟨b, hb⟩ := translate hy
  have he := h.product hν hS hp hP hQ hu hv ha hb
  rwa [shift hν hS hp hP hu hx, shift hν hS hp hQ hv hy, shift hν hS hp hP hu hy,
    shift hν hS hp hQ hv hx] at he

theorem Joint.agree (hm : 1 ≤ m) :
    Sparse.Agree (normalizedKernel P) (normalizedKernel Q) (m+m) := by
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  obtain ⟨_, ha⟩ := tracks hν (Visible.samples hν hS hp hu hP)
  obtain ⟨_, hb⟩ := tracks hν (Visible.samples hν hS hp hv hQ)
  have hk' := normalized_analytic hν hS hp hP
  have hl' := normalized_analytic hν hS hp hQ
  have hi : Function.Injective (![0, Pi.single 0 1] : Config 2 2) := by
    apply Matrix.injective_pair_iff_ne.mpr
    intro he
    simpa using congrFun he 0
  have he := normalized_axis hν hS hp hP hu
  have he' := normalized_axis hν hS hp hQ hv
  have hn := he'.trans_ne one_ne_zero
  let U := {z : Config 2 (m+m) | Function.Injective z}
  obtain ⟨z, hz⟩ := ordered_nonempty (m+m)
  have hw : Patch U := ⟨fun _ hz => hz, z, ordered_injective hz,
    mem_of_superset ((UniqueCFT.isOpen_distinct_config _).mem_nhds
      (ordered_injective hz)) subset_closure⟩
  obtain ⟨y, hy, hy'⟩ := hw.nonzero hb ht hl hl' hi hn hm
  change entry Q y ≠ 0 at hy'
  have hd : Read (normalizedKernel P) (normalizedKernel Q) m (entry P y / entry Q y) := by
    refine ⟨U, hw, fun x hx => ?_⟩
    change entry P x = _ * entry Q x
    rw [div_mul_eq_mul_div, eq_div_iff hy']
    exact h.all hν hS hp hP hQ hu hv hx hy
  exact (hd.multiple hk' hl' ha hb).agree hr hk ht hl hi (he.trans he'.symm) hn hm

omit hP hQ hu hv h in
theorem Family.shape (ht : Family ν S p) : Shape ν S p := by
  apply Shape.of_sparse hν hS hp
  intro P hP hu Q hQ hv
  exact (ht.and_eventually (eventually_ge_atTop 1)).mono
    fun _ hw => hw.1.agree hν hS hp hP hQ hu hv hw.2

omit hP hQ hu hv h in
theorem Test.shape (ht : Test ν) : Shape ν S p := (ht.family hν hS hp).shape hν hS hp

omit h in
theorem Compare.all (ht : Compare ν m) (hx : Function.Injective x) (hy : Function.Injective y) :
    entry P x * entry Q y = entry P y * entry Q x :=
  (ht.joint hν hS hp).all hν hS hp hP hQ hu hv hx hy

omit h in
theorem Compare.agree (ht : Compare ν m) (hm : 1 ≤ m) :
    Sparse.Agree (normalizedKernel P) (normalizedKernel Q) (m+m) :=
  (ht.joint hν hS hp).agree hν hS hp hP hQ hu hv hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
