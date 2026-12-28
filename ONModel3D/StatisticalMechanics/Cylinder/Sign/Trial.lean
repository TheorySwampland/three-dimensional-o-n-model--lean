module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Anchor
import Mathlib.Tactic

/-! Normalization of the single-path average in the remaining environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Stiffness

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}

/-- Averages in the environment left by the path from `j` to the applied field. -/
def trial (A : I → I → ℝ) (c x : I → ℝ) (j : I) (F : (I → ℝ) → ℝ) :=
  Wick.path A (fun k y => c k * mass A c y * F y) j x / first A c j x

def level (A : I → I → ℝ) (c : I → ℝ) (t : ℝ) (i : I) (x : I → ℝ) :=
  -Real.log (max (m A c x i) (Real.exp (-t)))

theorem continuous_level (t : ℝ) (i : I) : Continuous (level A c t i) :=
  ((continuous_m i).max continuous_const).log (fun _ =>
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne') |>.neg

variable {x : I → ℝ} {j : I} {F G : (I → ℝ) → ℝ}

theorem continuous_trial (hF : Continuous F) :
    Continuous (Wick.path A (fun k y => c k * mass A c y * F y) j) :=
  Wick.continuous_path (fun _ => (continuous_const.mul continuous_mass).mul hF) _

theorem trial_add (hF : Continuous F) (hG : Continuous G) :
    trial A c x j (fun y => F y + G y) = trial A c x j F + trial A c x j G := by
  simp only [trial, mul_add]
  rw [Mark.path_add (g := fun k y => c k * mass A c y * F y)
    (h := fun k y => c k * mass A c y * G y)
    (fun _ => (continuous_const.mul continuous_mass).mul hF)
    (fun _ => (continuous_const.mul continuous_mass).mul hG), add_div]

theorem trial_const_mul (w : ℝ) (hF : Continuous F) :
    trial A c x j (fun y => w * F y) = w * trial A c x j F := by
  simp only [trial, mul_left_comm (_ * mass A c _) w]
  rw [Mark.path_const_mul (g := fun k y => c k * mass A c y * F y) w
    (fun _ => (continuous_const.mul continuous_mass).mul hF), mul_div_assoc]

theorem trial_one (hs : ∀ i k, A i k = A k i) (hj : first A c j x ≠ 0) :
    trial A c x j (fun _ => 1) = 1 := by
  simp only [trial, mul_one, ← first_path hs, div_self hj]

theorem trial_const (hs : ∀ i k, A i k = A k i) (hj : first A c j x ≠ 0) (w : ℝ) :
    trial A c x j (fun _ => w) = w := by
  simpa only [mul_one, trial_one hs hj] using
    (trial_const_mul (A := A) (c := c) (x := x) (j := j) (F := fun _ => 1) w continuous_const)

theorem trial_m (hs : ∀ i k, A i k = A k i) (x : I → ℝ) (j i : I) :
    trial A c x j (fun y => m A c y i) = M A c x i j / m A c x j := by
  have he (k) (y : I → ℝ) : c k * mass A c y * m A c y i = c k * first A c i y := by
    rw [mul_assoc, m, mul_div_cancel₀ _ (mass_pos _).ne']
  simp only [trial, he]
  rw [M_comm hs x, M, m, entry_path hs, div_div_div_cancel_right₀ (mass_pos _).ne']

theorem trial_mono (hA : ∀ i k, 0 ≤ A i k) (hc : ∀ i, 0 ≤ c i) (hx : 0 ≤ x)
    (hj : 0 ≤ first A c j x) (hF : Continuous F) (hG : Continuous G)
    (hfg : ∀ y, 0 ≤ y → y ≤ x → F y ≤ G y) :
    trial A c x j F ≤ trial A c x j G := by
  refine div_le_div_of_nonneg_right (path_mono hA
    (fun _ => (continuous_const.mul continuous_mass).mul hF)
    (fun _ => (continuous_const.mul continuous_mass).mul hG) hx ?_ j) hj
  exact fun y hy h k => mul_le_mul_of_nonneg_left (hfg y hy h)
    (mul_nonneg (hc k) (mass_pos _).le)

theorem trial_nonneg (hA : ∀ i k, 0 ≤ A i k) (hc : ∀ i, 0 ≤ c i)
    (hj : 0 ≤ first A c j x) (hF : ∀ y, 0 ≤ F y) : 0 ≤ trial A c x j F :=
  div_nonneg (Wick.path_nonneg hA (fun i y =>
    mul_nonneg (mul_nonneg (hc i) (mass_pos _).le) (hF y)) _ _) hj

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
