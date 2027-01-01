module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The angular window and its parent have separated radii.
A harmless second support is kept at the root to use the same
family size throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (Strip Step Panel point angle)
open Refined.Piece (Edge edge)
open Refined.Clearance (Family)
open scoped ComplexConjugate

variable {u p q s w a t b r R : ℝ} {z y : ℂ} {k n j : ℕ}
    {K : Finset (ℂ × ℝ)}

def windows (k n j : ℕ) (R : ℝ) : Finset (ℂ × ℝ) :=
  {(point (angle k n j),R * Fan.width k n),
    (point (angle k (n-1) (j/2)),R * (2 * Fan.width k n))}

theorem bounds (hk : 0 < k) (hR : R ∈ Icc (128:ℝ) 129) (hw : Fan.width k n ≤ 1/10000) :
    Fan.width k n ≤ R * Fan.width k n ∧ R * (2*Fan.width k n) ≤ 1/2 := by
  have hp := Fan.positive hk n
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hR.1 hp.le,
    mul_le_mul_of_nonneg_right hR.2 hp.le,hp,hw]

theorem windows_radius (hk : 0 < k) (hR : R ∈ Icc (128:ℝ) 129)
    (hw : Fan.width k n ≤ 1/10000) (h : (z,r) ∈ windows k n j R) : r ≤ 1/2 := by
  simp only [windows,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
  have he := bounds hk hR hw
  rcases h with h|h <;> linarith only [h.2,he.1,he.2,Fan.positive hk n]

theorem window_pair (hk : 0 < k) (hR : R ∈ Icc (128:ℝ) 129)
    (hw : Fan.width k n ≤ 1/10000) (hs : s^4 ≤ Fan.width k n) :
    Family (windows k n j R) s 20 2 := by
  have he := bounds hk hR hw
  have hp := Fan.positive hk n
  unfold windows
  apply pair
  · constructor <;> dsimp <;> linarith only [he.1,he.2,hp,hs]
  · constructor <;> dsimp <;> linarith only [he.1,he.2,hp,hs]
  apply low
  dsimp
  linarith only [he.1,hs]

theorem parent (h : windows k n j R ⊆ K) : Edge K (Fan.parent (Fan.window k R) n j) := by
  cases n with
  | zero => simp [Fan.parent,Edge]
  | succ n =>
    have hd := edge (h (show (point (angle k ((n+1)-1) (j/2)),R * (2 * Fan.width k (n+1))) ∈
      windows k (n+1) j R by simp [windows]))
    rw [Fan.half,mul_div_cancel₀ _ two_ne_zero] at hd
    exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
