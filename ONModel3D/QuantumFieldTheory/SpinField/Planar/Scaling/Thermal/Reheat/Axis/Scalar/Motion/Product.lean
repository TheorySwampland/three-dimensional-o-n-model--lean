module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Limit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! A derivative of a product window is a sum of compact magnetic
words with one differentiated window at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical QFTInfra.Foundation MeasureTheory
open FirstZero.Ball (RealWord integrate)

variable {n : ℕ}

def slot (f : Fin n → RealTest) (u : Config 2 n) (j k : Fin n) : RealTest :=
  if k = j then LineDeriv.lineDerivOp (u j) (f j) else f k

@[simp] theorem slot_self (f : Fin n → RealTest) (u : Config 2 n) (j : Fin n) (x : Point 2) :
    slot f u j j x = fderiv ℝ (f j) x (u j) := by
  rw [slot, ite_eq_left rfl, SchwartzMap.lineDerivOp_apply_eq_fderiv]

theorem slot_of_ne (f : Fin n → RealTest) (u : Config 2 n) {j k : Fin n} (hk : k ≠ j) :
    slot f u j k = f k := ite_eq_right hk

theorem slot_support (f : Fin n → RealTest) (u : Config 2 n) (j k : Fin n) :
    tsupport ⇑(slot f u j k) ⊆ tsupport ⇑(f k) := by
  by_cases hk : k = j
  · subst k
    rw [slot, ite_eq_left rfl]
    exact SchwartzMap.tsupport_lineDerivOp_subset _ _
  · rw [slot_of_ne f u hk]

theorem slot_compact {f : Fin n → RealTest} (hf : ∀ k, HasCompactSupport ⇑(f k))
    (u : Config 2 n) (j k : Fin n) : HasCompactSupport ⇑(slot f u j k) :=
  (hf k).of_isClosed_subset (isClosed_tsupport _) (slot_support f u j k)

theorem fderiv_product (f : Fin n → RealTest) (u z : Config 2 n) :
    fderiv ℝ (fun w : Config 2 n => ∏ k, f k (w k)) z u =
      ∑ j, ∏ k, slot f u j k (z k) := by
  let D (k : Fin n) : Config 2 n →L[ℝ] ℝ :=
    (fderiv ℝ (f k) (z k)).comp (ContinuousLinearMap.proj k)
  have hd (k : Fin n) : HasFDerivAt (fun w : Config 2 n => f k (w k)) (D k) z :=
    (f k).differentiableAt.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) k z)
  have hp := HasFDerivAt.finsetProd (u := Finset.univ) fun k _ => hd k
  rw [hp.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only [D]
  rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ← Finset.prod_erase_mul Finset.univ (fun k => slot f u j k (z k)) hj, slot_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [slot_of_ne f u (Finset.mem_erase.mp hk).1]

theorem integral_product_derivative {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (l : Fin n → Fin 2) {f : Fin n → RealTest}
    (hf : ∀ k, HasCompactSupport ⇑(f k)) (u : Config 2 n) :
    (∫ z, Equator.Magnetic.kernel Q n l z *
      fderiv ℝ (fun w : Config 2 n => ∏ k, f k (w k)) z u) =
      ∑ j, RealWord Q l (slot f u j) := by
  obtain ⟨b, a, z, h⟩ := hQ
  have hs (j : Fin n) := Integral.represent h hS hg hη hc hC l (slot_compact hf u j)
  simp_rw [fderiv_product f u, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => (hs j).1)]
  exact Finset.sum_congr rfl fun j _ => (hs j).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
