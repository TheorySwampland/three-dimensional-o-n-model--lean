module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-!
# Square summation of a Wick majorant

Sum over all placements, with repeated labels allowed. The two
labels of a removed pair can be integrated out independently.
Cauchy-Schwarz on its partner choices costs one factorial.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology

namespace Weak


variable {ι V : Type} [Fintype ι] [LinearOrder ι] [Fintype V]

private def swap (i : ι) : Equiv.Perm ((ι → V) × V) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

private theorem update_sum (i : ι) (f : (ι → V) → ℝ) :
    (Fintype.card V : ℝ) * (∑ w, f w) = ∑ w, ∑ v, f (Function.update w i v) := by
  have h := (Equiv.sum_comp (swap i) (fun p => f p.1)).symm
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, swap, Equiv.coe_fn_mk] using h

private theorem pair_sum (K : V → V → ℝ) (i j : ι) (hij : j ≠ i)
    (F : (ι → V) → ℝ)
    (hi : ∀ w x, F (Function.update w i x) = F w)
    (hj : ∀ w y, F (Function.update w j y) = F w) :
    (Fintype.card V : ℝ)^2 * (∑ w, K (w i) (w j)^2 * F w) =
      (∑ x, ∑ y, K x y ^ 2) * (∑ w, F w) := by
  rw [sq, mul_assoc, update_sum i, update_sum j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  simp only [Function.update_self, Function.update_of_ne hij, hi, hj, Finset.sum_mul]

def placed (K : V → V → ℝ) (s : Finset ι) (w : ι → V) :=
  pairSum (fun i j => K (w i) (w j)) s

omit [Fintype ι] [Fintype V] in
theorem erase (K : V → V → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) (w : ι → V) (x : V) :
    placed K s (Function.update w i x) = placed K s w := by
  refine pairSum_congr s fun a ha b hb => ?_
  have h₁ : a ≠ i := fun h => hi (h ▸ ha)
  have h₂ : b ≠ i := fun h => hi (h ▸ hb)
  simp only [Function.update_of_ne h₁, Function.update_of_ne h₂]

theorem pair_step (K : V → V → ℝ) (i j : ι) (hij : j ≠ i)
    (s : Finset ι) (hi : i ∉ s) (hj : j ∉ s) :
    (Fintype.card V : ℝ)^2 * (∑ w, (K (w i) (w j) * placed K s w)^2) =
      (∑ x, ∑ y, K x y ^ 2) * (∑ w, placed K s w ^ 2) := by
  simp only [mul_pow]
  exact pair_sum K i j hij (fun w => placed K s w ^ 2)
    (fun _ _ => by rw [erase K hi]) (fun _ _ => by rw [erase K hj])


end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
