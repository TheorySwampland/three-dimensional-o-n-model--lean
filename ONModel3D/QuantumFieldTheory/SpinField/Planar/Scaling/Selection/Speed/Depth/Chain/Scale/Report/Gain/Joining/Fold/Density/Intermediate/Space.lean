module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
import Mathlib.Tactic.Linarith

/-! Insert a logarithmic scale between the selected displacement and the available number of layers. A single power now controls every requested exponential accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate

open Filter Asymptotics Real
open Meet (PositiveScale window)
open Scope (scale exact_window)
open scoped Topology

theorem space {l : Filter ℕ} {j R S : ℕ → ℕ} (h : Scope.Window l (scale j) R S) :
    ∃ y : ℕ → ℝ, PositiveScale l y ∧ (window y =o[l] fun s => (R s:ℝ)) ∧
      ∀ M : ℕ, ∀ᶠ s in l, y s ≤ exp (-(M:ℝ)*j s) := by
  let u := fun s => √((R s:ℝ)*window (scale j) s)
  obtain ⟨h₁,h₂⟩ := Meet.Weight.intermediate h.time
    (h.live.large.mono fun _ hs => zero_le_one.trans hs)
    (.of_forall fun _ => Nat.cast_nonneg _)
  have hg (B : ℝ) : ∀ᶠ s in l, B*window (scale j) s ≤ u s := by
    filter_upwards [(h₁.const_mul_left B).bound one_pos] with s hs
    rw [one_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
    exact (le_abs_self _).trans hs
  have ht : Tendsto u l atTop :=
    tendsto_atTop_mono' l ((hg 1).mono fun s hs => by simpa only [one_mul] using hs)
      h.live.window_top
  let y := fun s => exp (1-u s)
  have he : window y = u := by
    funext s
    rw [window,show y s = exp (1-u s) from rfl,Real.log_exp,sub_sub_cancel]
  refine ⟨y,⟨.of_forall fun _ => exp_pos _,?_⟩,by rw [he]; exact h₂,fun M => ?_⟩
  · have hz := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (exp 1)
    rw [mul_zero] at hz
    exact hz.congr fun s => by rw [show y s = exp (1-u s) from rfl,sub_eq_add_neg,Real.exp_add]; rfl
  filter_upwards [hg (M+1),h.live.large] with s hs hj
  rw [exact_window] at hs hj
  exact Real.exp_le_exp.mpr (by linarith only [hs,hj])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate
end
