module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Expansion

/-! # Repeated site terms canceled by alternation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

private theorem symmetric_sum {f : Label → Label → ℝ} (hf : ∀ a b, f b a = -f a b) :
    (∑ a, ∑ b, f a b) = 0 := by
  have h : (∑ a, ∑ b, f a b) = -(∑ a, ∑ b, f a b) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf a b
  linarith

theorem PairChain.cancel {T : PairForm} (h : PairChain T) {f : Label → Label → ℝ}
    (hf : ∀ a b, f b a = f a b) :
    (∑ a, ∑ b, T (probe a) (probe b) * f a b) = 0 := by
  apply symmetric_sum
  intro a b
  rw [h.swap (probe a), hf a b, neg_mul]

theorem TripleChain.swap_last {T : TripleForm} (h : TripleChain T) (p q r : Probe) :
    T p r q = -T p q r := by
  rw [h.cycle q p r, h.swap p q r]

theorem TripleChain.swap_outer {T : TripleForm} (h : TripleChain T) (p q r : Probe) :
    T r q p = -T p q r := by
  rw [h.swap q r p, h.cycle p q r]

variable {T : TripleForm} {f : Label → Label → Label → ℝ}

theorem TripleChain.cancel_left (h : TripleChain T) (hf : ∀ a b c, f b a c = f a b c) :
    (∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) * f a b c) = 0 := by
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_eq_zero fun c _ => (h.initial (probe c)).cancel
    (f := fun a b => f a b c) (fun a b => hf a b c)

theorem TripleChain.cancel_right (h : TripleChain T) (hf : ∀ a b c, f a c b = f a b c) :
    (∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) * f a b c) = 0 := by
  refine Finset.sum_eq_zero fun a _ => symmetric_sum fun b c => ?_
  rw [h.swap_last _ (probe b), hf a b c, neg_mul]

theorem TripleChain.cancel_outer (h : TripleChain T) (hf : ∀ a b c, f c b a = f a b c) :
    (∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) * f a b c) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => symmetric_sum fun a c => ?_
  rw [h.swap_outer (probe a) (probe b), hf a b c, neg_mul]

theorem bracket_flip (X Y : Motion) : bracket Y X = -bracket X Y := by
  apply Prod.ext <;> simp [bracket]
  exact (cross_anticomm _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
