module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion.Pair

/-!
# Fixed-width smearing on the lattice

The cell volumes and the mask refer to the original center and the
magnetic spectators. Only the spin moment sees the two displaced sites.
No lattice positions are deleted in this identity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical MeasureTheory QFTInfra.Foundation


variable {n : ℕ}

theorem word_magneticPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (t : Spacing) (R : ℕ+)
    (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2) (x : Fin (n+1) → Site) :
    word ν Δ B z D (ratioMesh t R) 0
      (Fin.cons (.spin i) (Fin.cons (.spin i) (.spin ∘ l)))
      (splitSites R j s x) = magneticPair ν z t R l j s i x := by
  have hspin : referenceSlot ∘ Sum.inl ∘ l = Slot.spin ∘ l := rfl
  simpa only [magneticPair, Fin.comp_cons, hspin, referenceSlot] using!
    word_reference_spin ν Δ B z D (ratioMesh t R) 0 (Fin.cons i (Fin.cons i l))
      (splitSites R j s x)

theorem word_growing_magnetic (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (t : Spacing) (R : ℕ+)
    (A : Tensor) (c : Part) (l : Fin n → Fin 2) (x : Fin (n+1) → Site) :
    word ν Δ B z D (ratioMesh t R) 0
      (Fin.cons (.tensor (component A c) (fun _ => .growing (fun _ => R))) (.spin ∘ l)) x =
      splitRatio z D Δ c t R * splitMagnetic ν Δ B z t R (component A c) l x := by
  have h := word_growing_component ν Δ B z D t (fun _ => R) 0 A c
    (.inl ∘ l) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at h
  refine h.trans ?_
  simp only [splitMagnetic, ← word_magneticPair ν Δ B z D, splitSites]
  rfl

theorem gridSum_const_mul (b : Spacing) (F : Config 2 n → ℝ)
    (u : ℝ) (X : (Fin n → Site) → ℝ) :
    gridSum b F (fun x => u * X x) = u * gridSum b F X := by
  simp only [gridSum, ← tsum_mul_left]
  exact tsum_congr fun _ => by ring

theorem gridSum_finsetSum {ι : Type*} (b : Spacing) {F : Config 2 n → ℝ}
    (hf : HasCompactSupport F) (s : Finset ι) (X : ι → (Fin n → Site) → ℝ) :
    gridSum b F (fun x => ∑ i ∈ s, X i x) = ∑ i ∈ s, gridSum b F (X i) := by
  simp only [gridSum, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => summable_weight b hf (X i))

/-- The right-hand tensor test retains exactly the same cubic component.
The ratio is independent of both the magnetic colors and the centers. -/
theorem lattice_growing_component (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (t : Spacing) (R : ℕ+)
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (c : Part) (m : Config 2 (n+1) → ℝ) :
    lattice ν Δ B z D (ratioMesh t R) 0 (fun _ => .growing (fun _ => R))
      f (fun y => component (A y) c) m =
    splitRatio z D Δ c t R * splitLattice ν Δ B z t R f (fun y => component (A y) c) m := by
  simp only [lattice, splitLattice, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases he : c = partOf b
  · subst c
    rw [← gridSum_const_mul]
    unfold slots
    congr 1
    funext x
    simpa only [component_pair] using
      word_growing_magnetic ν Δ B z D t R (Insertion.pair b) (partOf b) l x
  · simp only [gridSum, testWeight, component_wrong b he, zero_div, zero_mul, mul_zero,
      tsum_zero]

/-- Exchange the finite sums with the grid sum to place each of the
individual displaced words under its own Riemann sum. -/
theorem splitLattice_eq_sum (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (t : Spacing) (R : ℕ+)
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (m : Config 2 (n+1) → ℝ) :
    splitLattice ν Δ B z t R f A m =
      ∑ l, ∑ b, (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool, weight (Insertion.pair b) j s *
            ∑ i : Fin 2, gridSum (ratioMesh t R) (testWeight f A m l b)
              (magneticPair ν z t R l j s i) := by
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  unfold splitMagnetic
  simp only [gridSum_const_mul, gridSum_finsetSum _ (compact_testWeight hf hA m l b)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
