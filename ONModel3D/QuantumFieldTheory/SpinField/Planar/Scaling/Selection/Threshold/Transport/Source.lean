module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Approximation

/-! Real magnetic preparations on an arbitrary parameter space of
cluster laws. The input on the original lattice compares only scalar
readings. No matrix of changes of basis is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Submodule
open Collision (State)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {X I : Type*} [TopologicalSpace X] {Q : X → ↥(clusterLaws ν S p)}
    {F : X → Fiber} {u : ∀ x, I → (F x).E} {k : ℕ}

/-- Only the original compact magnetic moments occur on the
approximating side, even when the heat label grows. -/
def Moments (Q : X → ↥(clusterLaws ν S p)) (F : X → Fiber) (u : ∀ x, I → (F x).E) : Prop :=
  ∀ (n : ℕ) i j, Measured Q (fun x => ⟪((F x).heat ^ n) (u x i),u x j⟫_ℝ)

theorem Moments.continuous (h : Moments Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) (n : ℕ) (i j : I) :
    Continuous (fun x => ⟪((F x).heat ^ n) (u x i),u x j⟫_ℝ) :=
  (h n i j).continuous hν hS hp hQ

theorem Moments.readings (h : Moments Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) {x : X} (hx : ∀ i, u x i ∈ (F x).invariant) :
    Readings F u x := by
  have ht := h.continuous hν hS hp hQ
  refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_,hx⟩
  · simpa only [pow_zero,one_apply_eq_self] using (ht 0 i j).continuousAt (x := x)
  · simpa only [pow_one] using (ht 1 i i).continuousAt (x := x)
  · simpa only [pow_two] using! (ht 2 i i).continuousAt (x := x)

/-- A local finite cover and just the zeroth, first and second heat
moments control the multiplicity at a prescribed high reference. -/
theorem Moments.bound {x : X} [CompleteSpace (F x).E] (h : Moments Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) (hx : ∀ i, u x i ∈ (F x).invariant)
    (hc : Covers F u x ((F x).multiplicity + 1)) {B : ℝ}
    (hb : ∀ᶠ y in 𝓝 x, ‖(F y).heat‖ ≤ B) (hh : ∀ d ∈ (F x).bottoms, 3 < d) :
    ∀ᶠ y in 𝓝 x, (F y).multiplicity ≤ (F x).multiplicity :=
  FrameAt.multiplicity_le (hc.frameSizeAt (h.readings hν hS hp hQ hx) hb) hh

/-- Only detection of the cubic invariant vectors is required, even
when the prepared magnetic subspace is far from cyclic. -/
structure Source (Q : X → ↥(clusterLaws ν S p)) (F : X → Fiber) (u : ∀ x, I → (F x).E) :
    Prop where
  moments : Moments Q F u
  heat : ∀ x, Cut.Heat (F x).heat
  magnetic : ∀ x i, u x i ∈ (F x).magnetic
  invariant : ∀ x (n : ℕ) i, ((F x).heat ^ n) (u x i) ∈ (F x).invariant
  detect : ∀ x, ∀ e ∈ (F x).cubic, (∀ i, ⟪u x i,e⟫_ℝ = 0) → e = 0

omit [TopologicalSpace X] in
theorem Source.cyclic_le (h : Source Q F u) (x : X) :
    Cut.cyclic (F x).heat (u x) ≤ (F x).magnetic ⊓ (F x).invariant := by
  have hm (n : ℕ) (i : I) : ((F x).heat ^ n) (u x i) ∈ (F x).magnetic := by
    induction n with
    | zero => simpa using h.magnetic x i
    | succ n ih =>
      rw [pow_succ']
      apply (F x).mem_magnetic.mpr
      intro χ
      change (F x).project χ ((F x).heat (((F x).heat ^ n) (u x i))) = 0
      rw [← (F x).commute,(F x).mem_magnetic.mp ih χ,map_zero]
  refine topologicalClosure_minimal _ (span_le.mpr ?_) ?_
  · rintro _ ⟨⟨n,i⟩,rfl⟩
    exact ⟨hm n i,h.invariant x n i⟩
  have he : ((F x).magnetic : Set (F x).E) =
      ⋂ χ, {v | (F x).project χ v = 0} := by
    ext v
    simp only [SetLike.mem_coe,(F x).mem_magnetic,mem_iInter,mem_ofPred_eq]
  have hm' : IsClosed ((F x).magnetic : Set (F x).E) := by
    rw [he]
    exact isClosed_iInter fun χ => isClosed_eq ((F x).project χ).continuous continuous_const
  exact hm'.inter (F x).invariant_closed

theorem Source.table (h : Source Q F u)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Continuous Q) :
    ∃ w : ∀ x, ℕ × I → (F x).E,
      Cut.Table (fun x => (F x).heat) (Real.exp (-3))
        (fun x => (F x).magnetic ⊓ (F x).invariant) w :=
  Cut.table_of_detection (u := u) h.heat (h.moments.continuous hν hS hp hQ)
    h.cyclic_le h.detect

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport
