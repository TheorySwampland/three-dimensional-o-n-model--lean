module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Obtain the original low row from the full measured field, with one forward interpolation price at each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Finset Network Reference WordJet PowerSeries Lag
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {X I ρ : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype I] [Fintype ρ] {F : Flow.Frame ρ} {b : Book ρ}
    {E : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {s t j i k n h : ℕ} {x y : X} {z : ρ} {A : ℝ}
    {T : FormalMultilinearSeries ℝ X X} (u : OrthonormalBasis I ℝ X)

theorem rung (he : F.ends = b.ends) (hn : n ≤ k) (hA : 0 ≤ A)
    (hT : Lag.Panel.pullPrice u.toBasis T n ≤ A)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ o ≤ k,
      |Axis.field F b E t x y h i z o| ≤ A)
    (hd : |Axis.observable b E s j (Axis.scale F i h) z x y n -
      coeff n (pull u.toBasis T (fun r x => row F E t h i h z x (u r)) x y)| ≤ 1) :
    |Axis.observable b E s j (Axis.scale F i h) z x y n| ≤ 1+A*A := by
  have hh := Lag.Panel.pull_bound u.toBasis T (n := n)
    (f := fun r x => row F E t h i h z x (u r)) hA
    (fun a o ho w hw => by
      rw [coefficient he]
      exact hp w hw (u a) (u.orthonormal.norm_eq_one a).le o (ho.trans hn)) hx hy
  exact (sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub ..) hd)).trans
    (add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_right hT hA)))

theorem payment {δ ε : ℝ} {c : ℕ} (hε : 0 < ε) (hδ : 4*δ*c = ε) :
    ∀ᶠ j : ℕ in atTop, 1 + exp (δ*(↑(c*j):ℝ))*exp (δ*(↑(c*j):ℝ)) ≤ exp (ε*j) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hε))).eventually_ge_atTop 2]
    with j hj
  have hh : exp (δ*(↑(c*j):ℝ))*exp (δ*(↑(c*j):ℝ)) = exp (ε/2*j) := by
    rw [← Real.exp_add,Nat.cast_mul,← hδ]
    congr 1
    ring
  rw [hh,show exp (ε*j) = exp (ε/2*j)*exp (ε/2*j) by
    rw [← Real.exp_add,← add_mul,add_halves]]
  change 2 ≤ exp (ε/2*j) at hj
  linarith only [hj,mul_le_mul_of_nonneg_right hj (Real.exp_pos (ε/2*j)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
