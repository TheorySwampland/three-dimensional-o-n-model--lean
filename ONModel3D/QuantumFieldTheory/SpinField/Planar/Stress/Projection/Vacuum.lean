module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Limit

/-!
# The stress one-point function

For the empty magnetic word every pair has the same magnetic expectation.
The face weights cancel before taking the splitting limit. This treats
the separated one-point function and the compactly smeared insertion.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

private theorem pair_shape {α : Type} (a b : α) (u : Fin 0 → α) :
    Fin.cons a (Fin.cons b u) = ![a, b] := by
  funext i
  fin_cases i <;> rfl

private theorem unit_face_pair (hK : UnitTwoPoint K Δ)
    (hmag : ∀ n (u : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ u) x = K n u x)
    {r : ℝ} (hr : 0 < r) (x : Point 2) (i : Fin 2) (k : Fin 3) (s : Bool) :
    G 2 ![.inl i, .inl i] ![x + r • faceDirection k s, x - r • faceDirection k s] =
      (2 * r) ^ (-2 * Δ) := by
  have hn : x + r • faceDirection k s ≠ x - r • faceDirection k s := by
    rw [sub_eq_add_neg]
    exact fun he => smul_ne_zero hr.ne' (faceDirection_ne_zero k s)
      (neg_eq_self.mp (add_left_cancel he.symm))
  have he : (.inl ∘ ![i, i] : Fin 2 → Fin 2 ⊕ Tensor) = ![.inl i, .inl i] := by
    funext j
    fin_cases j <;> rfl
  rw [← he, hmag _ _ _ (Matrix.injective_pair_iff_ne.mpr hn)]
  let j : Fin (2 : ℕ+) := i
  refine (hK j j _ _ hn).trans ?_
  rw [ite_eq_left rfl]
  have hv (v : Point 2) : x + r • v - (x - r • v) = (2 * r) • v := by
    rw [mul_smul, two_smul]
    abel
  rw [hv]
  change QFTInfra.Foundation.radius ((2 * r) • faceDirection k s) ^ (-2 * Δ) = _
  rw [Geometry.radius_smul (by positivity), faceDirection_unit, mul_one]

theorem splitStress_empty (hK : UnitTwoPoint K Δ)
    (hmag : ∀ n (u : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ u) x = K n u x)
    (B : ℝ) {r : ℝ} (hr : 0 < r) (A : Tensor) (x : Point 2)
    (l : Fin 0 → Fin 2 ⊕ Tensor) (y : Config 2 0) :
    splitStress G Δ B r A x l y = 0 := by
  simp only [splitStress, pair_shape, unit_face_pair hK hmag hr, ← Finset.sum_mul,
    weight_sum, zero_mul, mul_zero]

variable {μ : FieldLaw 2} {B : ℝ} {T : Insertion}

theorem IsConformalStressTensor.onePoint (h : IsConformalStressTensor μ K Δ B G T)
    (hK : UnitTwoPoint K Δ) (A : Tensor) (x : Config 2 1) :
    G 1 ![.inr A] x = 0 := by
  have hx : Function.Injective x := Function.injective_of_subsingleton _
  rw [← Fin.cons_self_tail x] at hx ⊢
  have hs := Splitting.tendsto_head h.conformal.stress h.splitting hx ![] A
  have hl : (Fin.cons (.inr A) ![] : Fin 1 → Fin 2 ⊕ Tensor) = ![.inr A] := by
    funext i
    fin_cases i
    rfl
  rw [hl] at hs
  refine tendsto_nhds_unique hs (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (splitStress_empty hK h.magnetization B hr _ _ _ _).symm

theorem IsConformalStressTensor.insertion_empty (h : IsConformalStressTensor μ K Δ B G T)
    (hK : UnitTwoPoint K Δ) (f : Fin 0 → SpinTest 2)
    {A : Point 2 → Tensor} (hA : IsWindow A) : T 0 f A = 0 := by
  have ht := (h.insertion.limit 0 f (fun i => Fin.elim0 i) A hA).2
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [spinTestDensity, splitStress_empty hK h.magnetization B (show 0 < r from hr),
    zero_mul, Finset.sum_const_zero, integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
