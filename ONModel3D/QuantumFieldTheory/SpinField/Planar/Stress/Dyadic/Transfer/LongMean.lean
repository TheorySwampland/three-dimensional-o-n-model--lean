module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Fixed

/-! An integrable conditional price for long edges.
The tuple bound is proved before restoring the random table indices,
so that the remaining integration concerns only one scalar function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {ω : Sample} {k : Label} {n : ℕ} {E : ℝ}

def tuplePrice (k : ℕ) (W : Grid.Window) : ℝ :=
  972 * patchCapacity k ^ 3 * clusterPrice k W

theorem tuplePrice_pos (k : ℕ) : 0 < tuplePrice k W :=
  mul_pos (mul_pos (by norm_num) (pow_pos (patchCapacity_pos _) _)) (clusterPrice_pos W _)

private theorem one_count {I : Type} [Fintype I] {D : ℝ}
    (hn : n = 2 ∨ n = 3) (hd : Grid.dimension I ≤ D) :
    n.factorial * Chain.tupleCount I n ≤ 324 * D ^ 3 := by
  have h₂ : 0 ≤ Chain.tupleCount I 2 := by unfold Chain.tupleCount; positivity
  have h₃ : 0 ≤ Chain.tupleCount I 3 := by unfold Chain.tupleCount; positivity
  have hc := count_price hd
  have hp := pow_nonneg (zero_le_one.trans ((Grid.one_le_dimension I).trans hd)) 3
  rcases hn with rfl | rfl <;> norm_num [Nat.factorial] <;> linarith

theorem long_aggregate (hc : N.Comparable) (hn : n = 2 ∨ n = 3) (E : ℝ) :
    (n.factorial * Chain.tupleCount ↥(N.enlarged ω k) n +
      2 * n.factorial * Chain.tupleCount ↥(N.patch ω k) n) *
      Trim.meanPrice ↥(N.enlarged ω k) ↥(N.patch ω k) (rate N.k W) (budget N.k W) E ≤
      tuplePrice N.k W * N.depth k.1 ^ 21 * Real.sqrt E := by
  have hi : N.enlarged ω k ⊆ N.enlarged ω k := Finset.Subset.refl _
  have hj : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  have h₁ := one_count hn (N.patch_dimension hc hi)
  have h₂ := one_count hn (N.patch_dimension hc hj)
  have hp := Trim.meanPrice_nonneg ↥(N.enlarged ω k) ↥(N.patch ω k) E
    (rate_pos W N.k) (budget_one W N.k)
  rw [mul_assoc 2]
  refine (mul_le_mul (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ zero_le_two))
    (N.meanPrice_le W hc hi hj E) hp ?_).trans_eq ?_
  · have := capacity_pos N.k
    have := N.depth_one k.1
    positivity
  unfold tuplePrice patchCapacity
  ring

/-- Comparison of the two and three point families on the same
height layer. It is enough to know the average variation. -/
def MeanLong (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label) (E : ℝ) : Prop :=
  ∀ n : ℕ, n = 2 ∨ n = 3 → ∀ (s : ↥(N.enlarged ω k)) (t : ↥(N.patch ω k)),
    Trim.MeanChange Height.law.toMeasure
      (N.layerRow W ν r ω k (!k.1) (N.enlarged ω k) s)
      (N.layerRow W ν r ω k (!k.1) (N.patch ω k) t)
      (N.oldEntry ω k) ν (N.depth k.1) n E

theorem long_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hn : n = 2 ∨ n = 3) (h : N.MeanLong W ν r ω k E) :
    ∃ g : Height.Label → ℝ, Integrable g Height.law.toMeasure ∧
      (∫ η, g η ∂Height.law.toMeasure) ≤ tuplePrice N.k W * N.depth k.1 ^ 21 * Real.sqrt E ∧
      ∀ η, 0 ≤ g η ∧
        let z := replaceHeight (!k.1) ω η
        Chain.LongChange (N.largeTable W ν r z k) (N.patchTable W ν r z k)
          (N.oldEntry z k) ν (N.depth k.1) n (g η) := by
  let s := (N.largeTable W ν r ω k).root
  let t := (N.patchTable W ν r ω k).root
  have hℓ := N.layer_regular W r ω k (!k.1) (N.enlarged ω k) s hν hc
  obtain ⟨g, hg, hu, hv⟩ := (h n hn s t).uniform
    (N.layer_plan W ν r ω k (!k.1) (N.enlarged ω k) s (N.depth k.1))
    (N.layer_plan W ν r ω k (!k.1) (N.patch ω k) t (N.depth k.1))
    (rate_pos W N.k) (budget_one W N.k) (fun η => (hℓ η).signal ν (Or.inl rfl))
    (fun η => (hℓ η).velocity) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨g, hg, hu.trans (N.long_aggregate W hc hn E), fun η =>
    ⟨(hv η).1, N.refreshed_long W ν r s t η (hv η).2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
