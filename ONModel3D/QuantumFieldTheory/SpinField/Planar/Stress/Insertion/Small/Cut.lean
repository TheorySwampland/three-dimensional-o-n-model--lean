module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Strain

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Fixing the magnetic positions leaves a smooth cutoff around every
possible singularity of the center variable. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ C L : ℝ} {n j k : ℕ}
  {v : Fin 3 → RealTest} {y : Config 2 n} {x : Point 2}

def cut (k : ℕ) (y : Config 2 n) (x : Point 2) : ℝ :=
  centerMask n k (Fin.cons x y)

theorem cut_eq (k : ℕ) (y : Config 2 n) (x : Point 2) :
    cut k y x = ∏ a, gate k (y a) x := centerMask_cons _ _ _ _

theorem cut_smooth (k : ℕ) (y : Config 2 n) : ContDiff ℝ ∞ (cut k y) := by
  have he : ContDiff ℝ ∞ (fun x : Point 2 => (Fin.cons x y : Config 2 (n+1))) := by
    refine contDiff_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ i => simp only [Fin.cons_succ]; exact contDiff_const
  exact (centerMask_smooth n k).comp he

theorem cut_near (k : ℕ) (y : Config 2 n) (a : Fin n) : cut k y =ᶠ[𝓝 (y a)] 0 := by
  filter_upwards [gate_near k (y a)] with x hx
  rw [cut_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ a) hx

theorem cut_support (hy : Function.Injective y) (hx : x ∈ tsupport (cut k y)) :
    Function.Injective (Fin.cons x y) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,hy⟩
  rintro ⟨a,rfl⟩
  exact (notMem_tsupport_iff_eventuallyEq.mpr (cut_near k y a)) hx

theorem cut_away (h : cut k y x ≠ 0) (a : Fin n) : width k ≤ radius (y a - x) := by
  rw [← Geometry.radius_neg, neg_sub]
  by_contra! hx
  rw [cut_eq] at h
  exact h (Finset.prod_eq_zero (Finset.mem_univ a) (gate_zero hx.le))

theorem cut_far (h : ∀ a, 2 * width k ≤ dist x (y a)) : cut k y x = 1 := by
  rw [cut_eq]
  exact Finset.prod_eq_one fun a _ => gate_one (h a)

theorem cut_abs (k : ℕ) (y : Config 2 n) (x : Point 2) : |cut k y x| ≤ 1 := by
  have h := centerMask_mem_Icc n k (Fin.cons x y)
  exact (abs_of_nonneg h.1).trans_le h.2

def integrand (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (v : Fin 3 → RealTest)
    (k : ℕ) (y : Config 2 n) (x : Point 2) : ℝ :=
  cut k y x * G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y)

def center (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2) (v : Fin 3 → RealTest)
    (k : ℕ) (y : Config 2 n) : ℝ :=
  ∫ x, integrand G l v k y x

theorem integrand_integrable (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hv : ∀ b, HasCompactSupport ⇑(v b)) (hy : Function.Injective y) (k : ℕ) :
    Integrable (integrand G l v k y) :=
  (integrable_masked hc l hv (cut_smooth k y) (fun _ hx => cut_support hy hx)).1

theorem center_eq_charge (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hv : ∀ b, HasCompactSupport ⇑(v b)) (h : Apart k y) :
    center G l v k y = charge G l v k y := by
  have hm : cut k y = fun x => collisionMask n k (Fin.cons x y) := by
    funext x
    rw [cut, centerMask_cons, collisionMask_cons, h.mask_one, mul_one]
  exact (integrable_masked hc l hv (cut_smooth k y) (fun _ hx =>
    cut_support h.injective hx)).2.trans (congrArg (fun m => boundary G l v m y) hm)

theorem integrand_zero (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (k : ℕ) (hx : x ∉ tsupport (strain v)) :
    integrand G l v k y x = 0 := by
  rw [integrand]
  by_cases hm : cut k y x = 0
  · rw [hm,zero_mul]
  rw [entry_expansion hc.stress l (cut_support hy (subset_tsupport _ hm)),
    image_eq_zero_of_notMem_tsupport hx]
  simp

theorem width_le_one (k : ℕ) : width k ≤ 1 := by
  simpa [width] using width_antitone (Nat.zero_le k)

theorem width_step (k : ℕ) : width (k+1) = width k / 2 := by
  rw [width, width, pow_succ, mul_inv, div_eq_mul_inv]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
