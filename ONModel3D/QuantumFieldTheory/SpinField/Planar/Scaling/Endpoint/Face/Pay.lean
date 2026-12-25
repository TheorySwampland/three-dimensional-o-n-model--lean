module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Mirror

/-! The linear test for a single face. All readings outside the open
half of the free volume are set to zero. In particular, a vertex on the
mirror contributes one to the corresponding loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face

open NonGaussian Bridge
open StatisticalMechanics.Directional (adjacent)

variable {Λ : Finset Site} (F : Position.Fold ↥Λ)

/-- Read a matrix entry only if both sites lie strictly on the near side. -/
def entry (x y : Site) : Fold.Pay ↥Λ :=
  if h : x ∈ Λ ∧ y ∈ Λ then
    if Fold.near F ⟨x, h.1⟩ ∧ Fold.near F ⟨y, h.2⟩ then
      (ContinuousLinearMap.proj (φ := fun _ : ↥Λ => ℝ) ⟨y, h.2⟩).comp
        (ContinuousLinearMap.proj ⟨x, h.1⟩)
    else 0
  else 0

variable {K L : ↥Λ → ↥Λ → ℝ}

theorem entry_near (i j : ↥Λ) (hi : Fold.near F i) (hj : Fold.near F j) (K : ↥Λ → ↥Λ → ℝ) :
    entry F i.val j.val K = K i j := by
  rw [entry, dite_eq_left ⟨i.property, j.property⟩, ite_eq_left ⟨hi, hj⟩]
  rfl

theorem entry_outside (i : ↥Λ) (hi : ¬Fold.near F i) (K : ↥Λ → ↥Λ → ℝ) :
    entry F i.val i.val K = 0 := by
  rw [entry, dite_eq_left ⟨i.property, i.property⟩, ite_eq_right (not_and_of_not_left _ hi)]
  rfl

private theorem entry_eq (h : ∀ i j, Fold.near F i → Fold.near F j → K i j = L i j)
    (x y : Site) : entry F x y K = entry F x y L := by
  unfold entry
  split_ifs
  · rename_i hxy
    exact h _ _ hxy.1 hxy.2
  · rfl
  · rfl

private theorem entry_mono (h : K ≤ L) (x y : Site) : entry F x y K ≤ entry F x y L := by
  unfold entry
  split_ifs
  · exact h _ _
  · exact le_rfl
  · exact le_rfl

private theorem entry_diag (h : ∀ i, K i i = L i i) (x : Site) :
    entry F x x K = entry F x x L := by
  unfold entry
  split_ifs
  · exact h _
  · rfl
  · rfl

variable (R : ℕ) (c : ℝ) (A B : Site → Site → ℝ)

def cost (K : ↥Λ → ↥Λ → ℝ) : ℝ :=
  c * (1 - entry F 0 0 K) + ∑ x ∈ box R, ∑ y ∈ adjacent x,
    (A x y * (1 - entry F y y K) + B x y * entry F 0 x K)

private def pay : Fold.Pay ↥Λ :=
  (-c) • entry F 0 0 + ∑ x ∈ box R, ∑ y ∈ adjacent x,
    ((-A x y) • entry F y y + B x y • entry F 0 x)

private theorem supported : Fold.Supported F (pay F R c A B) := by
  intro K L h
  simp only [pay, add_apply, sum_apply, smul_apply, entry_eq F h]

private theorem admissible (hB : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y) :
    Fold.Admissible (pay F R c A B) := by
  intro K L h hdiag
  simp only [pay, add_apply, sum_apply, smul_apply, smul_eq_mul, entry_diag F hdiag]
  refine add_le_add le_rfl (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (entry_mono F h 0 x) (hB x hx y hy))

/-- The affine part of the cost accounts for all unweighted losses. -/
private theorem cost_eq (K : ↥Λ → ↥Λ → ℝ) :
    cost F R c A B K = (c + ∑ x ∈ box R, ∑ y ∈ adjacent x, A x y) + pay F R c A B K := by
  simp only [cost, pay, add_apply, sum_apply, smul_apply, smul_eq_mul, mul_sub, mul_one,
    neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

variable {F R c A B} {E : Type} [Fintype E] {g : Bridge.Graph ↥Λ E} {d : ℝ}

theorem compare (hc : Fold.Comparison F g)
    (hB : ∀ x ∈ box R, ∀ y ∈ adjacent x, 0 ≤ B x y)
    (hl : ∀ t : ↥Λ → ℝ, 0 ≤ t → t ≤ 1 →
      d ≤ cost F R c A B (response (Fold.interior F g) t)) :
    d ≤ cost F R c A B (Fold.difference F g) := by
  let k := c + ∑ x ∈ box R, ∑ y ∈ adjacent x, A x y
  have he (K : ↥Λ → ↥Λ → ℝ) : d ≤ cost F R c A B K ↔ 0 ≤ k - d + pay F R c A B K := by
    rw [cost_eq, sub_add_eq_add_sub, sub_nonneg]
  exact (he _).mpr (hc _ _ (supported F R c A B) (admissible F R c A B hB)
    (fun t h0 h1 => (he _).mp (hl t h0 h1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face
end
