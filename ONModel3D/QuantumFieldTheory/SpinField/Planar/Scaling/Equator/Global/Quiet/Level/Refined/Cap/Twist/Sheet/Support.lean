module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical carrier of the clipped charge and all its local
transverse probes fit the same boost. Undoing that boost costs one
twist power of the angular width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Real Set Metric
open scoped ComplexConjugate

variable {u w σ L r : ℝ} {z e : ℂ} {p : ℝ × ℂ}

open Fan

variable {k n j N : ℕ} {R c a d l : ℝ} {A : Set ℂ}

def carrier (k : ℕ) (R u : ℝ) (n j : ℕ) :=
  parent (window k R) n j ∩ region (radius u 1) (radius u 2) (angle k n (j+1))

theorem carrier_subset (hk : 0 < k) (hc : c ≤ 1/16) (hu : 0 < u) (hl : u ≤ 1/8)
    (hh : Height k N c u) (hn : n ≤ N) (hr : R ≤ 129)
    (hz : z ∈ carrier k R u n j) : closedBall z (u/16) ⊆ frame k u n j :=
  reserve hk hc hu hl hh hn hr ⟨hz.1,outer (radius_gap hu hl).1.order _ hz.2⟩

theorem arm (hk : 0 < k) (hc : c ≤ 1/16) (hu : 0 < u) (hl : u ≤ 1/8)
    (hh : Height k N c u) (hn : n ≤ N) (hj : j < count k n) (hr : R ∈ Icc (128:ℝ) 129) :
    let t := angle k n j
    let p := radius u 1
    let q := radius u 2
    let W := window k R
    ∀ z ∈ before p q t (parent W n j) ∪ after p q t (width k n) (W n j),
      closedBall z (u/16) ⊆ frame k u n j := by
  dsimp only
  rw [(cut (radius_gap hu hl).1 hk hc hh hn hj hr.1).whole,← next]
  exact fun _ hz => carrier_subset hk hc hu hl hh hn hr.2 hz

theorem size_pos (hL : 0 ≤ L) : 0 < size L := by
  unfold size
  positivity

theorem unit_fee (hs : |σ| = 1) (hw : w ∈ Ioc (0:ℝ) 1) (hL : 0 ≤ L) (d l : ℝ) :
    (size L*w)^d * exp (l*|σ*log w|) = size L^d * w^(d-l) := by
  have he : |σ*log w| = -log w := by
    rw [abs_mul,hs,one_mul,abs_of_nonpos (log_nonpos hw.1.le hw.2)]
  rw [he,mul_rpow (size_pos hL).le hw.1.le,mul_assoc,sub_eq_add_neg,rpow_add hw.1,
    Real.rpow_def_of_pos hw.1 (-l),show l * -log w = log w * -l by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
