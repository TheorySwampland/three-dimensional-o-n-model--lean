module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Window

/-! Compact even tests approximate every fixed logarithmic jet of the Poisson transform. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {b : ℝ}

private theorem error_transform (hb : 0 < b) (n : ℕ) :
    (fun t => transform (win b n) (Real.exp t) - Complex.ofReal (Real.exp (-b * Real.exp t))) =
      (fun t => transform ((win b n) - kernel b) (Real.exp t)) := by
  funext t
  have hi : Integrable (win b n) := (tests hb n).2.1.continuous.integrable_of_hasCompactSupport
    (tests hb n).2.2
  have hs := integrable_kernel hb
  have he (x : ℝ) : ‖Complex.exp (Complex.I * ↑(Real.exp t) * (x:ℂ))‖ ≤ 1 := by
    simp [Complex.norm_exp]
  have hv := transform_kernel hb (Real.exp t)
  rw [abs_of_pos (Real.exp_pos t)] at hv
  rw [← hv]
  unfold transform
  simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
  exact (integral_sub (hi.ofReal.mul_bdd (by fun_prop) (.of_forall he))
    (hs.ofReal.mul_bdd (by fun_prop) (.of_forall he))).symm

theorem windows (hb : 0 < b) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, (∀ x, g n (-x) = g n x) ∧ ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j : ℕ, j ≤ 2 → ∀ s : ℝ,
        ‖iteratedDeriv j (fun t => transform (g n) (Real.exp t) -
          Complex.ofReal (Real.exp (-b * Real.exp t))) s‖ ≤ ε / (1 + Real.exp s)^k := by
  refine ⟨win b,tests hb,fun k ε he => ?_⟩
  have h := residue hb
  apply Eventually.mono (p := fun n => ∀ j ∈ Finset.range 3, ∀ s : ℝ,
    ‖transform (euler^[j] (win b n - kernel b)) (Real.exp s)‖ ≤ ε / (1 + Real.exp s)^k) _
  · intro n hn j hj s
    rw [error_transform hb,h.logarithmic j n]
    exact hn j (Finset.mem_range.mpr (by omega)) s
  rw [eventually_all_finset]
  intro j _
  filter_upwards [(h.rotate j).bound k he] with n hn
  intro s
  exact hn (Real.exp s) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
