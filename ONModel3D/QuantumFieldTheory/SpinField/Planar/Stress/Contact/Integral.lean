module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Weight
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact.Diagonal

/-! A cutoff on all n+1 positions leaves a finite sum of compactly supported
continuous test densities. Splitting off the first coordinate preserves
volume and hence the original normalization of the magnetic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {m : Config 2 (n+1) → ℝ}

/-- The continuum integral with the very same cutoff used on the lattice. -/
def integral (G : ScalarStressKernel 2 (Fin 2)) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ) : ℝ :=
  ∫ p : Point 2 × Config 2 n, m (Fin.cons p.1 p.2) *
    spinTestDensity f (fun x l y =>
      G (n+1) (Fin.cons (.inr (A x)) (.inl ∘ l)) (Fin.cons x y)) p

/-- Fixed color and fixed tensor polarization term in the integral. -/
def density (G : ScalarStressKernel 2 (Fin 2)) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (m : Config 2 (n+1) → ℝ)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) (y : Config 2 (n+1)) : ℝ :=
  testWeight f A m l t y * G (n+1) (Fin.cons (.inr (Insertion.pair t)) (.inl ∘ l)) y

/-- The support can avoid the diagonals by means of the test windows, a
cutoff, or their intersection. -/
def DistinctSupport (f : Fin n → SpinTest 2) (A : Point 2 → Tensor)
    (m : Config 2 (n+1) → ℝ) : Prop :=
  ∀ l t, ∀ y ∈ tsupport (testWeight f A m l t), Function.Injective y

theorem distinctSupport_of_cut (hc : ∀ y ∈ tsupport m, Function.Injective y) :
    DistinctSupport f A m := by
  intro l t y hy
  apply hc y
  exact tsupport_mul_subset_left (g := fun v : Config 2 (n+1) =>
    (A (v 0) t.1 t.2 / 2) * ∏ i, f i (v i.succ) (l i)) hy

theorem distinctSupport_of_windows (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hd : ∀ x ∈ tsupport A, ∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) →
      Function.Injective (Fin.cons x y)) : DistinctSupport f A m := by
  intro l t y hy
  obtain ⟨p, hp, rfl⟩ := testWeight_support hf hA m l t hy
  exact hd p.1 hp.1 p.2 hp.2

theorem integrable_density (hg : G.IsConformal (fun _ => Δ))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hm : Continuous m) (hd : DistinctSupport f A m)
    (l : Fin n → Fin 2) (t : Fin 3 × Fin 3) : Integrable (density G f A m l t) := by
  have hc : Continuous (density G f A m l t) :=
    continuous_product (continuous_testWeight hA hm f l t) (hd l t) (hg.smooth _ _).continuousOn
  exact hc.integrable_of_hasCompactSupport ((compact_testWeight hf hA m l t).mul_right
    (f' := G (n+1) (Fin.cons (.inr (Insertion.pair t)) (.inl ∘ l))))

/-- Splitting off the first insertion introduces no extra Jacobian. -/
theorem integral_cons (F : Config 2 (n+1) → ℝ) :
    (∫ p : Point 2 × Config 2 n, F (Fin.cons p.1 p.2)) = ∫ y, F y := by
  have hm := (volume_preserving_piFinSuccAbove (n := n) (fun _ => Point 2) 0).symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero'] using hm.integral_comp' F

theorem integral_eq_sum (hg : G.IsConformal (fun _ => Δ))
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hm : Continuous m) (hd : DistinctSupport f A m) :
    integral G f A m = ∑ l, ∑ t, ∫ y, density G f A m l t y := by
  let F (y : Config 2 (n+1)) := ∑ l, ∑ t, density G f A m l t y
  have hi := integrable_density hg hf hA hm hd
  calc
    integral G f A m = ∫ p : Point 2 × Config 2 n, F (Fin.cons p.1 p.2) := by
      apply integral_congr_ae
      filter_upwards [ae_injective_cons n] with p hp
      simp only [spinTestDensity, Finset.mul_sum, F]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [kernel_pair hg.stress l hp _ (hA.2.1 _), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [density, testWeight, Fin.cons_zero, Fin.cons_succ]
      ring
    _ = ∫ y, F y := integral_cons F
    _ = _ := by
      unfold F
      rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ fun t _ => hi l t)]
      exact Finset.sum_congr rfl fun l _ => integral_finsetSum _ fun t _ => hi l t

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
