module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Annulus

/-! Translation, infinitesimal rotation and dilation charges at one magnetic point
are independent of the deletion scale inside its isolation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT

variable {n j k : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Point 2} {y : Config 2 n}

theorem entry_symm (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (a b : Fin 3) :
    entry G l y a b x = entry G l y b a x := by
  have h := (hg (n+1) (Fin.cons (.inr 0) (.inl ∘ l)) (Fin.cons x y) hxy 0).2.1
    (Matrix.single b a 1)
  simp only [Fin.cons_zero, Fin.update_cons_zero, Matrix.transpose_single] at h
  exact h

theorem entry_trace (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) :
    (∑ a : Fin 3, entry G l y a a x) = 0 := by
  have h := (hg (n+1) (Fin.cons (.inr 0) (.inl ∘ l)) (Fin.cons x y) hxy 0).2.2.1
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  rw [entry_expansion hg l hxy] at h
  simpa [Matrix.one_apply, ite_mul] using h

/-- Flux of the centered infinitesimal dilation. -/
def dilation (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (k : ℕ) (y : Config 2 n) : ℝ :=
  ∑ a : Fin 3, affine G l i a a k y

/-- Flux of rotation in a coordinate plane about the selected point. -/
def rotation (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (i : Fin n) (a b : Fin 3) (k : ℕ) (y : Config 2 n) : ℝ :=
  affine G l i a b k y - affine G l i b a k y

theorem dilation_eq (hg : G.IsConformal (fun _ => Δ)) (h : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) :
    dilation G l i j y = dilation G l i k y := by
  apply sub_eq_zero.mp
  rw [dilation, dilation, ← Finset.sum_sub_distrib]
  simp only [affine_sub hg h hjk]
  rw [← integral_finsetSum _ (fun a _ => band_entry_integrable hg h hjk l i a a)]
  have he (x : Point 2) : ∑ a, entry G l y a a x * band j k (y i) x = 0 := by
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport (band j k (y i))
    · rw [entry_trace hg.stress l (h.band_distinct hjk i hx), zero_mul]
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  simp only [he, integral_zero]

theorem rotation_eq (hg : G.IsConformal (fun _ => Δ)) (h : Apart j y) (hjk : j ≤ k)
    (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    rotation G l i a b j y = rotation G l i a b k y := by
  unfold rotation
  suffices affine G l i a b j y - affine G l i a b k y =
      affine G l i b a j y - affine G l i b a k y by linarith only [this]
  rw [affine_sub hg h hjk, affine_sub hg h hjk]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport (band j k (y i))
  · rw [entry_symm hg.stress l (h.band_distinct hjk i hx)]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
