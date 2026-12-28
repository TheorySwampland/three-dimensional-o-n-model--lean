module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Plane

/-!
# Signed internal and spatial symmetries of the reference limit
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction


open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {G : ScalarStressKernel 2 (Fin 2)}
    {n : ℕ} {x : Config 2 n}

theorem ReferenceValue.single (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (l : Fin 1 → Fin 2 ⊕ Tensor)
    (x : Config 2 1) : G 1 l x = 0 := by
  have hx : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
  refine tendsto_nhds_unique (h.at_mesh l hx) (tendsto_const_nhds.congr ?_)
  intro k
  exact (word_single hν Δ B z (integerMesh k) k
    (fun i => allowed_referenceSlot D integerMesh (l i)) (meshSite k ∘ x)).symm

theorem ReferenceValue.color (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (e : Equiv.Perm (Fin 2)) (u : Fin 2 → Bool) :
    G n l x = Splitting.character (Color.coeff u) l * G n (Splitting.relabel e ∘ l) x := by
  have hc : Splitting.character (Color.coeff u) (continuumLabel ∘ label ∘ referenceSlot ∘ l) =
      Splitting.character (Color.coeff u) l := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    cases l i <;> rfl
  have he : colorSlot e ∘ (referenceSlot ∘ l) =
      referenceSlot ∘ (Splitting.relabel e ∘ l) := by
    funext i
    simp only [Function.comp_apply]
    cases l i <;> rfl
  refine tendsto_nhds_unique (h.at_mesh l hx)
    ((tendsto_const_nhds.mul (h.at_mesh (Splitting.relabel e ∘ l) hx)).congr ?_)
  intro k
  have hu := word_color (s := referenceSlot ∘ l) hν Δ B z (integerMesh k) k e u
    (fun i => allowed_referenceSlot D integerMesh (l i)) (meshSite k ∘ x)
  rw [hc,he] at hu
  exact hu.symm

theorem ReferenceValue.color_odd (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (p : Fin 2 → Bool) (hp : Odd (Color.count p l)) :
    G n l x = 0 := by
  have he := h.color hν l hx (Equiv.refl _) (fun i => !(p i))
  rw [Color.relabel_id, Function.id_comp, Color.character p _, hp.neg_one_pow, neg_one_mul] at he
  exact neg_eq_self.mp he.symm

namespace Mirror

theorem cube_mulVec (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (x : Point 2) (i : Fin 3) :
    (cubeMatrix π s).mulVec x i = (direction (s i) : ℝ) * x (π i) := by
  simp [Matrix.mulVec, dotProduct, cubeMatrix, ite_mul]

theorem cube_injective (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Function.Injective (cubeMatrix π s).mulVec := by
  intro x y h
  funext j
  have he := congrFun h (π.symm j)
  rw [cube_mulVec, cube_mulVec, π.apply_symm_apply] at he
  exact mul_left_cancel₀ (show (direction (s (π.symm j)) : ℝ) ≠ 0 by
    cases s (π.symm j) <;> norm_num [direction]) he

theorem position_cube (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (a : Spacing) (x : Site) :
    position a (signedPermutation π (direction ∘ s) x) =
      (cubeMatrix π s).mulVec (position a x) := by
  funext i
  rw [cube_mulVec]
  simp [position, signedPermutation, mul_left_comm]

theorem word_cube (hν : IsFreeBoundaryState betaChi ν) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (b : Spacing) (k : ℕ)
    (l : Fin n → Fin 2 ⊕ Tensor) (x : Fin n → Site) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    word ν Δ B z D b k (referenceSlot ∘ transform (cubeMatrix π s) ∘ l)
        (signedPermutation π (direction ∘ s) ∘ x) =
      word ν Δ B z D b k (referenceSlot ∘ l) x := by
  let f (σ : SpinConfiguration 2) := ∏ i,
    reading Δ B z D b k (referenceSlot (l i))
      (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)
  have hf : Measurable f := Finset.measurable_fun_prod _ fun i _ =>
    ((reading_bounded Δ B z b k (allowed_referenceSlot D integerMesh (l i))).translate (x i)).1
  refine Eq.trans ?_ (integral_signedPermutation (Threshold.reflected hν).1.cubic π s hf)
  refine integral_congr_ae (.of_forall fun σ => Finset.prod_congr rfl fun i _ => ?_)
  let e := signedPermutation π (direction ∘ s)
  have he : QFTInfra.Lattice.MaximalCorrelation.translate (x i) (σ ∘ e) =
      QFTInfra.Lattice.MaximalCorrelation.translate (e (x i)) σ ∘ e := by
    funext y
    change σ (e (x i + y)) = σ (e (x i) + e y)
    congr 1
    funext j
    simp only [e, signedPermutation, Pi.add_apply, mul_add]
  change reading Δ B z D b k (referenceSlot (transform (cubeMatrix π s) (l i)))
    (QFTInfra.Lattice.MaximalCorrelation.translate (e (x i)) σ) =
      reading Δ B z D b k (referenceSlot (l i))
        (QFTInfra.Lattice.MaximalCorrelation.translate (x i) (σ ∘ e))
  rw [he]
  cases l i with
  | inl j =>
    have hz : e 0 = 0 := by funext v; simp [e,signedPermutation]
    simp only [referenceSlot,transform,reading,Function.comp_apply,hz]
  | inr A =>
    simp only [referenceSlot,transform,reading]
    erw [symmetricPart_transform (cubeMatrix π s) A]
    exact (readTensor_rotate Δ B z D b k _ (Splitting.symmetricPart_symm A) _ π s _).symm

end Mirror

/-- Cubic covariance holds for all separated configurations, without
requiring convergence of moving configurations outside the reference mesh. -/
theorem ReferenceValue.cubic (h : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    G n (transform (cubeMatrix π s) ∘ l) ((cubeMatrix π s).mulVec ∘ x) = G n l x := by
  let y (k : ℕ) := signedPermutation π (direction ∘ s) ∘ (meshSite k ∘ x)
  have hy : Tendsto (fun k => position (integerMesh k) ∘ y k) atTop
      (𝓝 ((cubeMatrix π s).mulVec ∘ x)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Function.comp_apply,y,Mirror.position_cube,Mirror.cube_mulVec]
    exact (tendsto_pi_nhds.mp (tendsto_meshSite (x i)) (π j)).const_mul _
  refine tendsto_nhds_unique (h n _ y _ ((Mirror.cube_injective π s).comp hx) hy)
    ((h.at_mesh l hx).congr ?_)
  intro k
  exact (Mirror.word_cube hν Δ B z D (integerMesh k) k l (meshSite k ∘ x) π s).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
