module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Column

/-! Products of the free layer operators with a time-dependent tilt.
A constant tilt on a central interval and zero on the two remaining
intervals gives exactly the moment of the shifted operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column

open StatisticalMechanics NonGaussian MeasureTheory Filter
open FixedCenter.Large.Cylinder (across)
open FixedCenter.Large.Charge (op_apply dot)
open LeeYang (prior)
open scoped ComplexConjugate

variable (B : Finset Site)

def travel (a : ℕ → ℝ) : ℕ → ℕ →
    C(Pattern 2 B, ℂ) →L[ℂ] C(Pattern 2 B, ℂ)
  | 0, _ => 1
  | n + 1, l => step B (a l) * travel a n (l + 1)

theorem travel_add (a : ℕ → ℝ) (k n l : ℕ) :
    travel B a (k + n) l = travel B a k l * travel B a n (l + k) := by
  induction k generalizing l with
  | zero => simp [travel]
  | succ k ih =>
    rw [Nat.succ_add, travel, ih, travel, mul_assoc,
      show l + 1 + k = l + (k + 1) by omega]

theorem travel_const {a : ℕ → ℝ} {n l : ℕ} {μ : ℝ}
    (h : ∀ j, l ≤ j → j < l + n → a j = μ) :
    travel B a n l = step B μ ^ n := by
  induction n generalizing l with
  | zero => rw [travel, pow_zero]
  | succ n ih =>
    rw [travel, h l le_rfl (by omega), ih (fun j hl hj => h j (by omega) (by omega)), pow_succ']

theorem travel_central (μ : ℝ) (k m n : ℕ) (hn : n = 2 * k + m) :
    travel B (across μ k (k + m)) n 0 =
      step B 0 ^ k * (step B μ ^ m * step B 0 ^ k) := by
  rw [show n = k + (m + k) by omega, travel_add, travel_add B _ m k, zero_add]
  have h₁ : travel B (across μ k (k+m)) k 0 = step B 0 ^ k :=
    travel_const B fun _ _ hj => ite_eq_right (by omega)
  have h₂ : travel B (across μ k (k+m)) m k = step B μ ^ m :=
    travel_const B fun _ hl hj => ite_eq_left ⟨hl, hj⟩
  have h₃ : travel B (across μ k (k+m)) k (k+m) = step B 0 ^ k :=
    travel_const B fun _ hl _ => ite_eq_right (by omega)
  rw [h₁, h₂, h₃]

def path (a : ℕ → ℝ) (n l : ℕ) (s : Fin (n+1) → Pattern 2 B) : ℂ :=
  ∏ j : Fin n, link B (a (l + j)) (s j.castSucc, s j.succ)

theorem path_cons (a : ℕ → ℝ) (n l : ℕ) (x : Pattern 2 B) (s : Fin (n+1) → Pattern 2 B) :
    path B a (n+1) l (Fin.cons x s) = link B (a l) (x, s 0) * path B a n (l+1) s := by
  unfold path
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
  rw [Fin.val_succ, show l + (j.val + 1) = l + 1 + j by omega]
  rfl

theorem path_integral (a : ℕ → ℝ) (n l : ℕ) (f g : C(Pattern 2 B, ℂ)) :
    (∫ s, f (s 0) * path B a n l s * g (s (Fin.last n))
      ∂Measure.pi fun _ : Fin (n+1) => prior ↥B 2) =
    ∫ x, f x * travel B a n l g x ∂prior ↥B 2 := by
  induction n generalizing l f with
  | zero =>
    refine Eq.trans ?_ ((measurePreserving_funUnique (prior ↥B 2) (Fin 1)).integral_comp'
      (fun x => f x * g x))
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [path, Fin.prod_univ_zero, mul_one]
    rfl
  | succ n ih =>
    have hc : Continuous fun s : Fin (n+1+1) → Pattern 2 B =>
        f (s 0) * path B a (n+1) l s * g (s (Fin.last (n+1))) := by
      unfold path
      refine ((f.continuous.comp (continuous_apply 0)).mul ?_).mul
        (g.continuous.comp (continuous_apply _))
      exact continuous_finsetProd _ fun j _ =>
        (link B (a (l+j))).continuous.comp
          ((continuous_apply j.castSucc).prodMk (continuous_apply j.succ))
    rw [FixedCenter.Large.Cylinder.integral_cons _ hc]
    refine integral_congr_ae (.of_forall fun x => ?_)
    let p : C(Pattern 2 B, ℂ) := ⟨fun y => link B (a l) (x, y),
      (link B _).continuous.comp (continuous_const.prodMk continuous_id)⟩
    dsimp only
    rw [travel, mul_apply_eq_comp, step, op_apply]
    change _ = f x * ∫ y, p y * travel B a n (l + 1) g y ∂prior ↥B 2
    rw [← ih (l+1) p, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [path_cons, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
    simp only [p, ContinuousMap.coe_mk, mul_assoc]

theorem central_integral (μ : ℝ) (k m n : ℕ) (hn : n = 2 * k + m) :
    (∫ s, wall B (s 0) * path B (across μ k (k + m)) n 0 s * wall B (s (Fin.last n))
      ∂Measure.pi fun _ : Fin (n+1) => prior ↥B 2).re = shifted B k m μ := by
  rw [path_integral, travel_central B μ k m n hn, mul_apply_eq_comp, mul_apply_eq_comp]
  unfold shifted FixedCenter.Large.Charge.moment
  rw [← (step_positive B 0).pow_symm, dot]
  simp only [Complex.conj_eq_iff_im.mpr (wall_real B _).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column
end
