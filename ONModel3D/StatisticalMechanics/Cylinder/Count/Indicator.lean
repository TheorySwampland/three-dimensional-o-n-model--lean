module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Count.Tests

/-! Natural multiplicity sums can be tested over the original index set, including a continuum of energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {ι κ : Type} {B M : ℝ}
variable {s : Series ι} {t : Series κ} {f g : ℝ → ℝ} {ε δ : ℝ}
variable {a b : ℝ} {n l : ℕ}

theorem Series.Counts.real (h : s.Counts a b n) :
    HasSum (fun i => (s.m i : ℝ) * pulse a b (s.x i)) (n : ℝ) := by
  have e : HasSum ((fun i => (s.m i : ℝ)) ∘
      (Subtype.val : {i : ι // s.x i ∈ Ioo a b} → ι)) (n : ℝ) := by
    unfold Counts at h
    exact h.map (Nat.castRingHom ℝ) (continuous_of_discreteTopology)
  refine ((hasSum_subtype_iff_indicator (s := {i : ι | s.x i ∈ Ioo a b})
    (f := fun i => (s.m i : ℝ))).mp e).congr_fun fun i => ?_
  simp [Set.indicator_apply, pulse, mul_ite]

theorem Tests.squeeze (h : Tests a b δ f g) (hs : s.Control B M) (hn : s.Counts a b n) :
    s.test f ≤ (n : ℝ) ∧ (n : ℝ) ≤ s.test g := by
  constructor
  · refine hasSum_le (fun i => ?_) (hs.hasSum h.left) hn.real
    rw [Series.weight, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lower _) (Nat.cast_nonneg _)
  refine hasSum_le (fun i => ?_) hn.real (hs.hasSum h.right)
  rw [Series.weight, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.upper _) (Nat.cast_nonneg _)

theorem Tests.equal (h : Tests a b δ f g) (hs : s.Control B M) (hn : s.Counts a b n)
    (he : ∀ i, δ ≤ |s.x i - a| ∧ δ ≤ |s.x i - b|) :
    s.test f = (n : ℝ) ∧ s.test g = (n : ℝ) := by
  have eq : s.test f = s.test g := by
    refine tsum_congr fun i => ?_
    rw [Series.weight, mul_assoc, mul_assoc, h.agree _ (he i).1 (he i).2]
  obtain ⟨h₁, h₂⟩ := h.squeeze hs hn
  exact ⟨le_antisymm h₁ (h₂.trans eq.ge), le_antisymm (eq.ge.trans h₁) h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
