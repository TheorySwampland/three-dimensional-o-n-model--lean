module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Graph

/-!
# Multiplication of the true pinning costs

When the retained graph splits into disjoint subgraphs, both the
orthogonally pinned partition function and the free test integrals
factor with one independent multiplier for each component.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    {S O T : Finset I} {D : K → Finset I} {x y : E → I} {J L : E → ℝ}
    {W F : K → (I → Circle) → ℝ} {C : K → ℝ}

theorem PinBound.product
    (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
    (hw : ∀ k, Continuous (W k)) (hp : ∀ k z, 0 < W k z)
    (hdep : ∀ k z w, (∀ i ∈ D k, z i = w i) → W k z = W k w)
    (hc : ∀ k, PinBound (W k) (S ∩ D k) (T ∩ D k) (C k)) :
    PinBound (fun z => ∏ k, W k z) S T (∏ k, C k) := by
  intro a ha hb
  rw [pinned_independent_prod hd hw hdep, pinned_independent_prod hd hw hdep,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun k _ => (pinned_pos _ (hw k) (hp k) _).le) fun k _ => ?_
  have he : (S ∪ T) ∩ D k = (S ∩ D k) ∪ (T ∩ D k) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, or_and_right]
  rw [he]
  exact hc k a (fun i hi => ha i (Finset.mem_inter.mp hi).1)
    (fun i hi => hb i (Finset.mem_inter.mp hi).1)

theorem product_upper (H : Separates x y J L S O T)
    (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
    (hw : ∀ k, Continuous (W k)) (hp : ∀ k z, 0 < W k z)
    (hdep : ∀ k z w, (∀ i ∈ D k, z i = w i) → W k z = W k w)
    (he : graphWeight x y L = fun z => ∏ k, W k z)
    (hC : ∀ k, 0 < C k) (hc : ∀ k, PinBound (W k) (S ∩ D k) (T ∩ D k) (C k))
    (hf : ∀ k, Continuous (F k)) (hn : ∀ k z, 0 ≤ F k z)
    (hu : ∀ k z w, (∀ i ∈ S ∩ D k, z i = w i) → F k z = F k w) :
    Twist.average (graphWeight x y J) (fun z => ∏ k, F k z) ≤
      (∏ k, C k) * ∏ k, Twist.average (W k) (F k) := by
  have hpin : PinBound (graphWeight x y L) S T (∏ k, C k) :=
    he.symm ▸ PinBound.product hd hw hp hdep hc
  have h := average_upper H (Finset.prod_pos fun k _ => hC k) hpin
    (continuous_finsetProd Finset.univ fun k _ => hf k)
    (fun z => Finset.prod_nonneg fun k _ => hn k z)
    (fun z w hzw => Finset.prod_congr rfl fun k _ => hu k z w fun i hi =>
      hzw i (Finset.mem_inter.mp hi).1)
  rw [he, average_prod hd hw hf hdep (fun k z w heq => hu k z w fun i hi =>
    heq i (Finset.mem_inter.mp hi).2)] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate
end
