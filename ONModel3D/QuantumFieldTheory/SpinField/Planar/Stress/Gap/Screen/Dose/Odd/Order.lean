module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Odd.Bridge

/-!
# Absolute comparison of marked amplitudes
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd

open StatisticalMechanics Stiffness FixedCenter.Large.Wick
open MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
    {p q a b : V → ℝ} {f g : (V → ℝ) → ℝ}

private theorem path_abs_le (hJ : ∀ i j, 0 ≤ J i j)
    {P Q : V → (V → ℝ) → ℝ} (hP : ∀ i, Continuous (P i))
    (hQ : ∀ i, Continuous (Q i)) (h : ∀ i t, |P i t| ≤ Q i t) (i : V) (r : V → ℝ) :
    |path J P i r| ≤ path J Q i r := by
  have hlo := path_nonneg hJ
    (g := fun j t => Q j t + P j t) (fun j t => by linarith only [(abs_le.mp (h j t)).1]) i r
  have hhi := path_nonneg hJ
    (g := fun j t => Q j t + (-1) * P j t) (fun j t => by linarith only [(abs_le.mp (h j t)).2]) i r
  rw [Mark.path_add hQ hP] at hlo
  rw [Mark.path_add (h := fun j t => (-1) * P j t) hQ (fun j => continuous_const.mul (hP j)), Mark.path_const_mul _ hP] at hhi
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem bridge_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : ∀ t, 0 ≤ f t) (r : V → ℝ) : 0 ≤ bridge J p q f r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i)
    (path_nonneg hJ (fun j t => mul_nonneg (hq j) (hf t)) i r)

theorem bridge_abs_le (hJ : ∀ i j, 0 ≤ J i j) (hp : ∀ i, |p i| ≤ q i) (ha : ∀ i, |a i| ≤ b i)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, |f t| ≤ g t) (r : V → ℝ) :
    |bridge J p a f r| ≤ bridge J q b g r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul (hp i) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hp i))
  refine path_abs_le hJ (fun _ => continuous_const.mul hf) (fun _ => continuous_const.mul hg)
    (fun j t => ?_) i r
  change |a j * f t| ≤ b j * g t
  rw [abs_mul]
  exact mul_le_mul (ha j) (h t) (abs_nonneg _) ((abs_nonneg _).trans (ha j))

theorem bridge_mono (hJ : ∀ i j, 0 ≤ J i j) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, f t ≤ g t) (r : V → ℝ) :
    bridge J p q f r ≤ bridge J p q g r := by
  have he := bridge_nonneg (f := fun t => g t + (-1) * f t) hJ hp hq
    (fun t => by linarith only [h t]) r
  rw [bridge_add (g := fun t => (-1)*f t) J p q hg (continuous_const.mul hf), bridge_const _ _ _ _ hf] at he
  linarith only [he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose.Odd
end
