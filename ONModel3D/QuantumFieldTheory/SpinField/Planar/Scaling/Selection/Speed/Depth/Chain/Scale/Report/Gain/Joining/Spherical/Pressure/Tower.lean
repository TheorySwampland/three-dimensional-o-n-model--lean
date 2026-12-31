module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Vacuum
import Mathlib.Tactic.Linarith

/-! The layer calculation uses the same scale change on the three
inputs. Its exact partition identity is needed only on the doubled
ball, and its linear bound only at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

structure Tower (V : ℕ → Type*) [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (m : ℕ) (r C L : ℝ) where
  count : ℕ → ℕ
  Z : ∀ j, V j → ℝ
  P : ∀ j, V j → ℝ
  sign : ∀ j, V j →L[ℝ] V j
  T : ∀ j, V j → V (j+1)
  D : ∀ j, V j → V j →L[ℝ] V (j+1)
  regular : ∀ j < m, Regular (T j) (D j) r C
  normalized : ∀ j < m, T j 0 = 0
  slope : ∀ j < m, ‖D j 0‖ ≤ L-1
  symmetry : ∀ j < m, ∀ x : V j, ‖x‖ ≤ r+r → sign (j+1) (T j x) = T j (sign j x)
  scalar : ∀ j ≤ m, ∀ x : V j, ‖x‖ ≤ r →
    ∃ F, Transfer x (sign j) (.id ℝ ℝ) (P j) F r C L
  factor : ∀ j < m, ∀ x : V j, ‖x‖ ≤ r+r →
    Z j x = exp (count j * P j x) * Z (j+1) (T j x)
  last : ∀ x : V m, ‖x‖ ≤ r+r → Z m x = exp (count m * P m x)

namespace Tower

variable (w : Tower V m r C L)

def Runs (s : ∀ j, State (V j)) : Prop :=
  ∀ j < m, s (j+1) = (s j).next (w.T j) (w.D j)

theorem evolution {s : ∀ j, State (V j)} (hr : 0 < r)
    (hs : w.Runs s)
    (hb : ∀ j ≤ m, ‖(s j).B‖ ≤ r ∧ C*‖(s j).B‖ ≤ 1) :
    Target.Evolution s w.sign m r C L := by
  intro j hj
  have he (x : V j) (hx : ‖x‖ ≤ r) : (w.sign (j+1) ∘ w.T j) =ᶠ[𝓝 x] w.T j ∘ w.sign j := by
    filter_upwards [continuous_norm.continuousAt.eventually_le_const
      (show ‖x‖ < r+r by linarith)] with y hy
    exact w.symmetry j hj y hy
  obtain ⟨h₁,h₂⟩ := hb j hj.le
  have hl := linear_bound (w.regular j hj) h₁ h₂ (w.slope j hj)
  exact ⟨_,_,⟨w.regular j hj,w.normalized j hj,by linarith,he _ h₁,he 0 (by simpa using hr.le)⟩,
    (w.slope j hj).trans (sub_le_self _ zero_le_one),hs j hj⟩

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
