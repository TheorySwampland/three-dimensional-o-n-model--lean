module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Mark
import Mathlib.Tactic

/-! Changing the signs of the amplitudes and comparing path sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Function

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

omit [Fintype I] [DecidableEq I] in
theorem extend_abs (x : I → ℝ) : extend |x| = |extend x| := by
  funext i
  cases i <;> simp [extend]

theorem mass_abs (x : I → ℝ) : mass A c |x| = mass A c x := by
  rw [mass, extend_abs, Wick.partition]
  exact Wick.average_abs _ _

theorem first_abs (i : I) (x : I → ℝ) : first A c i |x| = first A c i x := by
  rw [first, extend_abs, Wick.pair]
  exact Wick.average_abs _ _

theorem m_abs (x : I → ℝ) : m A c |x| = m A c x := by
  funext i
  rw [m, mass_abs, first_abs]
  rfl

theorem entry_abs (i j : I) (x : I → ℝ) : entry A c i j |x| = entry A c i j x := by
  rw [entry, extend_abs]
  exact congrArg (3 * ·) (Wick.four_abs _ _ _ _ _)

theorem M_abs (x : I → ℝ) : M A c |x| = M A c x := by
  funext i j
  rw [M, mass_abs, entry_abs]
  rfl

omit [Fintype I] in
theorem sweep_mono {f g : (I → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : I → ℝ} (hx : 0 ≤ x) (hle : ∀ y, 0 ≤ y → y ≤ x → f y ≤ g y) (i : I) :
    Wick.sweep i f x ≤ Wick.sweep i g x := by
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (hx i)
    ((hf.comp (Wick.continuous_line i x)).intervalIntegrable _ _)
    ((hg.comp (Wick.continuous_line i x)).intervalIntegrable _ _) ?_) (hx i)
  intro t ht
  refine hle (update x i t) (fun j => ?_) (fun j => ?_)
  · by_cases hj : j = i
    · subst j
      simpa using ht.1
    simpa [hj] using hx j
  · by_cases hj : j = i
    · subst j
      simpa using ht.2
    simp [hj]

theorem path_mono {f g : I → (I → ℝ) → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) {x : I → ℝ} (hx : 0 ≤ x)
    (hle : ∀ y, 0 ≤ y → y ≤ x → ∀ i, f i y ≤ g i y) (i : I) :
    Wick.path A f i x ≤ Wick.path A g i x := by
  refine (Wick.summable_walk hf i x).tsum_le_tsum (fun n => ?_) (Wick.summable_walk hg i x)
  change Wick.walk A f n i x ≤ Wick.walk A g n i x
  induction n generalizing x i with
  | zero => exact sweep_mono (hf i) (hg i) hx (fun y h₀ hy => hle y h₀ hy i) i
  | succ n ih =>
    rw [Wick.walk, Wick.walk]
    refine sweep_mono
      (continuous_finsetSum _ fun j _ => continuous_const.mul (Wick.continuous_walk hf n j))
      (continuous_finsetSum _ fun j _ => continuous_const.mul (Wick.continuous_walk hg n j)) hx ?_ i
    intro y h₀ hy
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (ih h₀ (fun z hz hzy => hle z hz (hzy.trans hy)) j) (hA i j)

theorem M_le_product (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (x : I → ℝ) (i j : I) :
    M A c x i j ≤ m A c x i * m A c x j := by
  rw [← M_abs, ← m_abs]
  suffices aux : ∀ r : I → ℝ, 0 ≤ r → M A c r i j ≤ m A c r i * m A c r j from
    aux _ (abs_nonneg x)
  intro r hr
  rw [mul_comm]
  change entry A c i j r / mass A c r ≤ m A c r j * (first A c i r / mass A c r)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mass_pos _).le
  rw [first_path hs i, entry_path hs, ← Stiffness.Mark.path_const_mul
    (g := fun k y => c k * mass A c y) _
    (fun _ => continuous_const.mul continuous_mass)]
  refine path_mono hA (fun _ => continuous_const.mul (continuous_first _))
    (fun _ => continuous_const.mul (continuous_const.mul continuous_mass)) hr ?_ i
  intro y hy h k
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (mass_pos y)).mp
    (m_mono hs hA hc (x := y) (y := r) (fun l => by
      rw [abs_of_nonneg (hy l)]
      exact h l) j)) (hc k)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
