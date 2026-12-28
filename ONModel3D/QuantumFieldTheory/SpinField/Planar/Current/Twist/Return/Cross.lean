module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

/-! Charge substitution for a double mark at one site and a simple
mark in the other layer at the observation site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open StatisticalMechanics PhaseDiagram Susceptibility.Average

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

private theorem cost {U V W H N A : ℝ} (hv : 0 < V) (hw : 0 < W) (hu : 0 ≤ U)
    (hn : 0 ≤ N)
    (ha : (N / V * (U / V - U / W) + U / W * (H / W - N / V)) / 2 ≤ A) :
    V / W * U * ((H - N) / 2) ≤ V * W * A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (mul_pos hv hw).le)
  field_simp
  linarith only [mul_nonneg (mul_nonneg hn hu) (sq_nonneg (W - V))]

/-- The physical charges are `P+i` and `-P+i`. Choosing `P = 2x`
gives the mixed double-charge estimate. -/
theorem crossing (P : V → ℤ) (i : V)
    (hv : 0 < R.read (mark (P + unit i))) (hw : 0 < R.read (mark (-P + unit i))) :
    let A := P + unit i
    let B := -P + unit i
    let U := R.read (mark P)
    let V₁ := R.read (mark A)
    let W := R.read (mark B)
    let H := R.read (mark (P - (unit i + unit i)))
    let N := R.read (mark (P + (unit i + unit i)))
    V₁ / W * U * ((H - N) / 2) ≤ V₁ * W * (1 - loop R i A B - upper R A i * lower R B i) := by
  intro A B U V₁ W H N
  refine cost hv hw (R.read_nonneg _) (R.read_nonneg _) ?_
  have hu : upper R A i = N / V₁ := by simp only [upper,A,add_assoc,N,V₁]
  have hl : lower R A i = U / V₁ := by simp only [lower,A,add_sub_cancel_right,U,V₁]
  have hw' : lower R B i = U / W := by simp only [lower,B,add_sub_cancel_right,read_neg,U,W]
  have hh : upper R B i = H / W := by
    have he : B + unit i = -(P - (unit i + unit i)) := by unfold B; abel
    rw [upper,he,read_neg]
  rw [← hu,← hl,← hw',← hh]
  exact branch R i A B hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
