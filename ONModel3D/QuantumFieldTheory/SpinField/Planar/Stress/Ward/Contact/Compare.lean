module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Pair

/-! Comparison after averaging the integrand over one orbit. Only the
part with exactly one close magnetic leg uses the spin-two estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

variable {n : ℕ} {f : Fin (n+1) → SpinTest 2} {x : Point 2} {i : Fin (n+1)}
  {l : Fin (n+1) → Fin 2} {y : Config 2 (n+1)} {u v C P Q : ℝ} {j : ℕ} {a : Mode}

theorem clear_ae (x : Point 2) (k : Fin 3) (i : Fin (n+1)) :
    ∀ᵐ y, Clear x k i y :=
  movedSum_ae (ConstructiveQFT.Model.Ising3D.ScalingLimit.ae_injective_config (n+1)) x k i

private theorem compare_four {a b c d p q r s : ℝ}
    (ha : |a| ≤ p) (hb : |b| ≤ q) (hc : |c| ≤ r) (hd : |d| ≤ s) :
    |a+b+c+d| ≤ p+q+r+s :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

theorem compare_sum {D S E R : Config 2 (n+1) → ℝ} {k : Fin 3}
    (hy : Clear x k i y) (hr : ∀ y, 0 ≤ R y)
    (he : ∀ y, Function.Injective y → |D y - S y| ≤ E y)
    (hs : |movedSum x k i S y| ≤ R y) :
    |movedSum x k i D y| ≤ movedSum x k i (fun w => E w + R w) y := by
  have h₁ : |movedSum x k i D y - movedSum x k i S y| ≤ movedSum x k i E y := by
    have heq : movedSum x k i D y - movedSum x k i S y =
        movedSum x k i (fun w => D w - S w) y := by
      unfold movedSum
      ring
    rw [heq]
    exact compare_four (he _ hy.1) (he _ hy.2.1) (he _ hy.2.2.1) (he _ hy.2.2.2)
  have h₂ : R y ≤ movedSum x k i R y :=
    le_trans (le_trans (le_add_of_nonneg_right (hr _)) (le_add_of_nonneg_right (hr _)))
      (le_add_of_nonneg_right (hr _))
  have h₃ := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁)
  refine h₃.trans ((add_le_add le_rfl (hs.trans h₂)).trans_eq ?_)
  unfold movedSum
  ring

theorem sample_integral_le (hr : Control G Δ B n a P Q q)
    (hP : 0 < P) (hQ : 0 < Q) (hf : TestBound f C) (hv : 8*shellSize j ≤ v)
    (i : Fin (n+1)) (x : Point 2) (l : Fin (n+1) → Fin 2)
    (he : Integrable (errorMajorant Δ P C f i x (shellSize j) v))
    (hs : Integrable (signalMajorant Δ Q C f i x (shellSize j) v)) :
    |∫ y, sample G Δ B q a j f x i l y| ≤
      (∫ y, errorMajorant Δ P C f i x (shellSize j) v y) +
      (∫ y, signalMajorant Δ Q C f i x (shellSize j) v y) := by
  have hu := shellSize_pos j
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have he' := errorMajorant_nonneg (Δ := Δ) hf.pos hP hu f i x v
  have hs' := signalMajorant_nonneg (Δ := Δ) hf.pos hQ hu hv' f i x
  rw [← integral_add he hs]
  refine integral_le_movedSum (x := x) (k := a.1) (i := i)
    (he.add hs) (fun w => add_nonneg (he' w) (hs' w)) ?_
  filter_upwards [clear_ae x a.1 i] with y hy
  exact compare_sum hy hs' (fun _ hi => hr.error hP hf i j x v l hi) (hr.signal hQ hf hv l hy)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
