module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Riemann
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Linear

/-! One tensor and a word of magnetic windows. The cutoff may depend on all
positions, while the matrix polarization of each word is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {a : ℕ → Spacing} {W : Part → Width}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {m : Config 2 (n+1) → ℝ}

/-- The tensor is first, followed by the ordered magnetic labels. -/
def slots (W : Part → Width) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) : Fin (n+1) → Slot :=
  Fin.cons (.tensor (Insertion.pair t) W) (.spin ∘ l)

/-- The continuous test, including the position cutoff. -/
def testWeight (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (y : Config 2 (n+1)) : ℝ :=
  m y * ((A (y 0) t.1 t.2 / 2) * ∏ i, f i (y i.succ) (l i))

/-- Sum over the magnetic colors and over the symmetric matrix units. -/
def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ)
    (W : Part → Width) (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (m : Config 2 (n+1) → ℝ) : ℝ :=
  ∑ l, ∑ t, gridSum b (testWeight f A m l t) (word ν Δ B z D b k (slots W l t))

theorem slots_allowed (hw : ∀ c, Fits D a (W c)) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    ∀ i, Allowed D a (slots W l t i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨Insertion.pair_symm t, hw⟩
  · simp [slots, Allowed]

theorem slots_coefficient (D : Calibration) (W : Part → Width)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    ∏ i, coefficient D (slots W l t i) = 1 := by
  rw [Fin.prod_univ_succ]
  simp [slots, coefficient]

theorem slots_label (W : Part → Width) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    continuumLabel ∘ label ∘ slots W l t =
      Fin.cons (.inr (Insertion.pair t)) (.inl ∘ l) := by
  rw [slots, Fin.comp_cons, Fin.comp_cons]
  rfl

theorem continuous_testWeight (hA : IsWindow A) (hm : Continuous m)
    (f : Fin n → SpinTest 2) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    Continuous (testWeight f A m l t) := by
  apply hm.mul
  refine (((hA.continuous_entry t.1 t.2).comp (continuous_apply 0)).div_const 2).mul ?_
  exact continuous_finsetProd _ fun i _ =>
    (EuclideanSpace.proj (l i)).continuous.comp ((f i).continuous.comp (continuous_apply i.succ))

private theorem continuous_cons :
    Continuous (fun p : Point 2 × Config 2 n => (Fin.cons p.1 p.2 : Config 2 (n+1))) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_apply j).comp continuous_snd

theorem testWeight_support (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (m : Config 2 (n+1) → ℝ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    tsupport (testWeight f A m l t) ⊆
      (fun p : Point 2 × Config 2 n => (Fin.cons p.1 p.2 : Config 2 (n+1))) ''
        Insertion.testSupport f A := by
  refine closure_minimal ?_ ((Insertion.testSupport_compact hf hA).image continuous_cons).isClosed
  intro y hy
  apply Function.mem_support.mp at hy
  refine ⟨(y 0, Fin.tail y), ⟨?_, ?_⟩, Fin.cons_self_tail y⟩
  · by_contra hx
    have hz : A (y 0) = 0 := image_eq_zero_of_notMem_tsupport hx
    exact hy (by simp [testWeight, hz])
  · intro i
    by_contra hx
    have hz : f i (y i.succ) = 0 := image_eq_zero_of_notMem_tsupport hx
    have hp : ∏ j, f j (y j.succ) (l j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz]; rfl)
    exact hy (by simp [testWeight, hp])

theorem compact_testWeight (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (m : Config 2 (n+1) → ℝ) (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) :
    HasCompactSupport (testWeight f A m l t) :=
  ((Insertion.testSupport_compact hf hA).image continuous_cons).of_isClosed_subset
    (isClosed_tsupport _) (testWeight_support hf hA m l t)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
