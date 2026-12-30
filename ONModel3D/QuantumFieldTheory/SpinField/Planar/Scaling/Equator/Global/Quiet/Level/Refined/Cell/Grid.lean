module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Three distances give coordinates on the chart. The anchor points
in a window of the three-strip product lie within sixteen mesh widths
of one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable {a : ℝ} {D : ι → Set ℂ} {i j : ι} {w c : ℂ}

private theorem square_bound (ha : 0 < a) (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 6)
    (hc : ‖c‖ ≤ 6) (hd : |dist z c - dist w c| ≤ 2*a) :
    |dist z c ^ 2 - dist w c ^ 2| ≤ 48*a := by
  have hl : dist z c ≤ 12 := by
    rw [dist_eq_norm]
    linarith only [hz,hc,norm_sub_le z c]
  have hr : dist w c ≤ 12 := by
    rw [dist_eq_norm]
    linarith only [hw,hc,norm_sub_le w c]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg),mul_comm]
  exact (mul_le_mul hd (show dist z c + dist w c ≤ 24 by linarith only [hl,hr])
    (add_nonneg dist_nonneg dist_nonneg) (mul_nonneg two_pos.le ha.le)).trans_eq (show 2*a*24 = 48*a by ring)

theorem coordinates (ha : 0 < a) (hz : ‖z‖ ≤ 6) (hw : ‖w‖ ≤ 6)
    (h₀ : |dist z 0 - dist w 0| ≤ 2*a)
    (h₁ : |dist z 6 - dist w 6| ≤ 2*a)
    (h₂ : |dist z (6*Complex.I) - dist w (6*Complex.I)| ≤ 2*a) :
    dist z w ≤ 16*a := by
  have hi := abs_le.mp (square_bound ha hz hw (by norm_num) h₀)
  have hj := abs_le.mp (square_bound ha hz hw (by norm_num) h₁)
  have hk := abs_le.mp (square_bound ha hz hw (by norm_num [norm_mul]) h₂)
  norm_num [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply] at hi hj hk
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  have hx : |z.re-w.re| ≤ 8*a := by rw [abs_le]; constructor <;> linarith only [hi,hj]
  have hy : |z.im-w.im| ≤ 8*a := by rw [abs_le]; constructor <;> linarith only [hi,hk]
  linarith only [hx,hy]

variable [Fintype ι]

theorem grid_separates (ha : 0 < a) (hi : ‖anchor D i‖ ≤ 6) (hj : ‖anchor D j‖ ≤ 6)
    (hd : 16*a < dist (anchor D i) (anchor D j)) : (grid D a).separated i j :=
  fun h => hd.not_ge (coordinates ha hi hj (strip_close ha h.1) (strip_close ha h.2.1)
    (strip_close ha h.2.2))

theorem grid_far (ha : 0 < a) (hs : 5*r ≤ a) (hf : Fine D r)
    (h : (grid D a).separated i j) : apart D (3*r) i j := by
  have he (c : ℂ) (hd : ¬ (strip D c a).close i j) : apart D (3*r) i j := by
    unfold Valuation.Strips.close at hd
    rcases lt_or_ge ((strip D c a).label j + 1) ((strip D c a).label i) with h₁|h₁
    · exact (strip_gap hf ha hs c j i h₁).flip
    exact strip_gap hf ha hs c i j (lt_of_not_ge fun h₂ => hd ⟨h₁,h₂⟩)
  by_contra hn
  exact h ⟨by_contra fun h₀ => hn (he _ h₀),by_contra fun h₁ => hn (he _ h₁),
    by_contra fun h₂ => hn (he _ h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
