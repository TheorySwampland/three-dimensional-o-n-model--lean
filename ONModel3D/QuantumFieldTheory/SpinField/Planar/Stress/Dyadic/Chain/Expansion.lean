module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Table

/-!
# Multilinear alternating forms on the six sensor directions

Expanding one argument and using alternation suffices to put every
slot in a single fixed rigid-motion basis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

structure PairChain (T : PairForm) : Prop where
  expand : ∀ p q, T p q = ∑ a, value p (probe a) * T (probe a) q
  swap : ∀ p q, T q p = -T p q

structure TripleChain (T : TripleForm) : Prop where
  expand : ∀ p q r, T p q r = ∑ a, value p (probe a) * T (probe a) q r
  swap : ∀ p q r, T q p r = -T p q r
  cycle : ∀ p q r, T q r p = T p q r

theorem vertex_pair (J : Jet) (x : Point 2) : PairChain (vertexChain J x) :=
  ⟨fun p q => expansion (firstLinear x (J x) q) p, first_swap _ _⟩

theorem edge_triple (J : Jet) (H : Potential) (x y : Point 2) :
    TripleChain (edgeChain J H x y) :=
  ⟨fun p q r => expansion (edgeLinear J H x y q r) p, edge_swap _ _ _ _, edge_cycle _ _ _ _⟩

theorem PairChain.right {T : PairForm} (h : PairChain T) (p q : Probe) :
    T p q = ∑ b, value q (probe b) * T p (probe b) := by
  rw [h.swap q p, h.expand q p, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [h.swap (probe b) p, mul_neg]

theorem PairChain.all {T : PairForm} (h : PairChain T) (p q : Probe) :
    T p q = ∑ a, ∑ b, value p (probe a) * value q (probe b) * T (probe a) (probe b) := by
  rw [h.expand p q]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.right (probe a) q, Finset.mul_sum]
  simp only [mul_assoc]

theorem TripleChain.last {T : TripleForm} (h : TripleChain T) (p q r : Probe) :
    T p q r = ∑ c, value r (probe c) * T p q (probe c) := by
  rw [h.cycle r p q, h.expand r p q]
  exact Finset.sum_congr rfl fun c _ => by rw [h.cycle (probe c) p q]

theorem TripleChain.initial {T : TripleForm} (h : TripleChain T) (r : Probe) :
    PairChain (fun p q => T p q r) :=
  ⟨fun p q => h.expand p q r, fun p q => h.swap p q r⟩

theorem TripleChain.all {T : TripleForm} (h : TripleChain T) (p q r : Probe) :
    T p q r = ∑ a, ∑ b, ∑ c, value p (probe a) * value q (probe b) * value r (probe c) *
      T (probe a) (probe b) (probe c) := by
  rw [(h.initial r).all p q]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.last (probe a) (probe b) r, Finset.mul_sum]
  simp only [mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
