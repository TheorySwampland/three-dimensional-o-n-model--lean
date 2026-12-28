module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Reference.Index

/-! Reference-word limits alone control all doubled reference products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {Δ B : ℝ} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)} {m : ℕ}

private abbrev Symmetry := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

private def conjugate (g : Symmetry) : Fin 2 ⊕ Tensor → Fin 2 ⊕ Tensor
  | .inl i => .inl i
  | .inr A => .inr (cubeMatrix g.1 g.2 * A * (cubeMatrix g.1 g.2).transpose)

private theorem reference_reflect (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (n : Normal) (g : Symmetry) (hg : n.mirror 0 = signedPermutation g.1 (direction ∘ g.2))
    (b : Spacing) (k : ℕ) (l : Fin 2 ⊕ Tensor) :
    n.reflect 0 (reading Δ B z D b k (referenceSlot l)) =
      reading Δ B z D b k (referenceSlot (conjugate g l)) := by
  funext σ
  cases l with
  | inl i => simp [Normal.reflect, referenceSlot, reading, conjugate]
  | inr A =>
    simp only [Normal.reflect, hg, referenceSlot, reading, conjugate,
      Mirror.symmetricPart_transform]
    exact Mirror.readTensor_rotate Δ B z D b k _ (Splitting.symmetricPart_symm A) _ _ _ _

private def doubleLabel (l : Fin m → Fin 2 ⊕ Tensor) (S : Finset (Fin m)) (g : Symmetry) :
    Fin (Fintype.card (S ⊕ S)) → Fin 2 ⊕ Tensor :=
  pack (Sum.elim (fun i : S => l i) (fun i : S => conjugate g (l i)))

private theorem double_reading (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (n : Normal) (g : Symmetry) (hg : n.mirror 0 = signedPermutation g.1 (direction ∘ g.2))
    (b : Spacing) (k : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) (S : Finset (Fin m)) :
    pack (doubledReading n (fun i => reading Δ B z D b k (referenceSlot (l i))) S) =
      fun i => reading Δ B z D b k (referenceSlot (doubleLabel l S g i)) := by
  funext i
  dsimp only [pack, doubledReading, Function.comp_apply, doubleLabel]
  cases (Fintype.equivFin (S ⊕ S)).symm i with
  | inl j => rfl
  | inr j => exact reference_reflect Δ B z D n g hg b k (l j)

theorem reference_bound (h : ReferenceValue ν Δ B z D G) (l : Fin m → Fin 2 ⊕ Tensor) :
    ProductBound integerMesh (fun k => word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l)) :=
  productBound_of_limit (f := G m l) fun hu _ _ hi hx => h.reindex l hu hi hx

theorem reference_squareBound (h : ReferenceValue ν Δ B z D G) (l : Fin m → Fin 2 ⊕ Tensor) :
    SquareBound ν integerMesh
      (fun k i => reading Δ B z D (integerMesh k) k (referenceSlot (l i))) := by
  intro C ρ hC hρ S
  choose M hM hb using fun g : Symmetry => reference_bound h (doubleLabel l S g) C ρ hC hρ
  refine ⟨∑ g, M g, Finset.sum_nonneg (fun g _ => hM g), ?_⟩
  filter_upwards [eventually_all.mpr hb] with k hk y hy n
  obtain ⟨π, s, hg⟩ := mirror_signedPermutation n
  let g : Symmetry := (π, s)
  rw [double_reading Δ B z D n g hg]
  refine (le_abs_self _).trans ((hk g y hy).trans ?_)
  exact Finset.single_le_sum (f := M) (fun t _ => hM t) (Finset.mem_univ g)

/-- On the fixed reciprocal mesh the reference value limit and reflection
positivity suffice for the single-cut interpolation criterion. -/
theorem reference_cutFamily (hν : IsReflectionPositiveState ν.toMeasure)
    (h : ReferenceValue ν Δ B z D G) (l : Fin m → Fin 2 ⊕ Tensor) :
    Chart.CutFamily integerMesh
      (fun k => word ν Δ B z D (integerMesh k) k (referenceSlot ∘ l)) :=
  (reference_squareBound h l).cutFamily hν integerMesh_vanishing
    (fun k i => IsBoundedObservable.of_continuous (Mirror.continuous_reading Δ B z D _ k (l i)))
    (r := fun _ => Mirror.width D)
    (by simpa only [zero_mul] using integerMesh_vanishing.mul_const ((Mirror.width D : ℕ) : ℝ))
    (fun k i => Mirror.reading_local Δ B z D _ k (l i))

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
