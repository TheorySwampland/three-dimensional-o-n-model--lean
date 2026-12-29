module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Section.Norm

/-! One continuous unit-time packet for each tensor entry suffices.
Its translated derivatives give the full diagonal norm at time two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Set

theorem Approximable.member {X ι : Type*} [TopologicalSpace X] {H : X → Type*}
    [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    {V : ∀ x, ι → H x} {U : ∀ x, H x} (h : Approximable V U) (x : X) :
    U x ∈ (Submodule.span ℂ (range (V x))).topologicalClosure := by
  rw [← Finsupp.range_linearCombination ℂ (v := V x)]
  change U x ∈ closure (range (Finsupp.linearCombination ℂ (V x)))
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨a,ha⟩ := h x (ε/2) (half_pos hε)
  exact ⟨_,⟨a,rfl⟩,by rw [dist_eq_norm]; exact ha.self_of_nhds.trans_lt (half_lt_self hε)⟩

variable {K : Set (FieldLaw 2)} {M : ∀ Q ∈ K, Reflection Q}
  {T : ∀ Q, Q ∈ K → Entries}

def Packets {K : Set (FieldLaw 2)} (M : ∀ Q ∈ K, Reflection Q)
    (T : ∀ Q, Q ∈ K → Entries) (D : ℝ) : Prop :=
  ∀ i j : Fin 3, ∃ X : ∀ x : K, (M x x.property).Space,
    Approximable (fun x : K => (M x x.property).vector) X ∧
      (∀ x, ‖X x‖ ≤ D) ∧ ∀ x p,
        ⟪X x,(M x x.property).vector p⟫_ℂ = reading (T x x.property) i j 1 p

theorem Packets.unit (a : Packets M T D) (hQ : Q ∈ K) :
    UnitBound (M Q hQ) (T Q hQ) D := by
  intro i j c
  obtain ⟨X,_,hb,hr⟩ := a i j
  let x : K := ⟨Q,hQ⟩
  have he : Finsupp.linearCombination ℂ (reading (T Q hQ) i j 1) c =
      ⟪X x,Finsupp.linearCombination ℂ (M Q hQ).vector c⟫_ℂ := by
    change Finsupp.linearCombination ℂ (reading (T x x.property) i j 1) c = _
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,inner_smul_right,
      smul_eq_mul,← hr x]
    rfl
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))

theorem Packets.approximate (a : Packets M T D)
    (hs : ∀ Q hQ i j, Sphere.Translates (fun n l y => T Q hQ n l y i j))
    (hd : ∀ Q hQ, RegularAtProbes (T Q hQ))
    {E : ℝ} (h : ∀ Q hQ, Bounds (M Q hQ) (T Q hQ) E) :
    Approximable (fun x : K => (M x x.property).vector)
      (fun x : K => (h x x.property).vector 2) := by
  choose X ha hb hr using fun i => a i 0
  let U (i : Fin 3) (x : K) := differential (M x x.property) i (1/2) (X i x)
  have hU : Approximable (fun x : K => (M x x.property).vector) (fun x => ∑ i, U i x) :=
    Approximable.sum (u := U) Finset.univ fun i _ =>
      (ha i).differential (hb i) i (by norm_num)
  have he : (fun x : K => (h x x.property).vector 2) = fun x => ∑ i, U i x := by
    funext x
    exact vector_eq (h x x.property) (hs x x.property) (hd x x.property)
      (fun i => X i x) (fun i => hr i x) (hU.member x)
  rw [he]
  exact hU

theorem Packets.diagonal [FirstCountableTopology K] {S : LatticeFamily} {η c C : ℝ}
    (a : Packets M T D) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hk : K ⊆ family S)
    (hs : ∀ Q hQ i j, Sphere.Translates (fun n l y => T Q hQ n l y i j))
    (hd : ∀ Q hQ, RegularAtProbes (T Q hQ))
    {E : ℝ} (h : ∀ Q hQ, Bounds (M Q hQ) (T Q hQ) E) :
    Continuous fun x : K => ‖(h x x.property).vector 2‖^2 :=
  (a.approximate hs hd h).continuous_norm_sq (continuous_gram hS hg hη hc hk M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
