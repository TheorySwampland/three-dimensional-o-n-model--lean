module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.MatrixMoment

/-! Longitudinal covariance comparison on every finite easy-plane graph,
with the same unnormalized partition function on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory

namespace EasyPlane

variable {V E : Type} [Fintype V] [Fintype E] (G : EasyPlane V E) (w : V → Profile)

theorem raw_linearPair (i j : V) (a b c d : ℝ) :
    G.raw w (fun ω => (a*bitZero (ω i) + b*bitOne (ω i)) *
      (c*bitZero (ω j) + d*bitOne (ω j))) =
      a*c * G.raw w (fun ω => bitZero (ω i) * bitZero (ω j)) +
      a*d * G.raw w (fun ω => bitZero (ω i) * bitOne (ω j)) +
      b*c * G.raw w (fun ω => bitOne (ω i) * bitZero (ω j)) +
      b*d * G.raw w (fun ω => bitOne (ω i) * bitOne (ω j)) := by
  have he (x y : Rotor) : (a*bitZero x + b*bitOne x) * (c*bitZero y + d*bitOne y) =
      a*c * (bitZero x * bitZero y) + a*d * (bitZero x * bitOne y) +
      b*c * (bitOne x * bitZero y) + b*d * (bitOne x * bitOne y) := by ring
  simp_rw [he]
  rw [raw_add _ _ (by fun_prop) (by fun_prop),raw_add _ _ (by fun_prop) (by fun_prop),
    raw_add _ _ (by fun_prop) (by fun_prop),raw_scale,raw_scale,raw_scale,raw_scale]

theorem axis_covariance (i j : V) :
    |G.raw w (fun ω => axis (ω i) * axis (ω j)) * (∫ ω, G.weight ω ∂productLaw w) -
      G.raw w (fun ω => axis (ω i)) * G.raw w (fun ω => axis (ω j))| ≤
      G.raw w (fun ω => planeX (ω i) * planeX (ω j)) * (∫ ω, G.weight ω ∂productLaw w) := by
  have h := G.marked_regular i j w
  rw [G.openMatrix_eq w i j] at h
  have hp := pairMatrix_bound (h.2 0 2) (h.2 0 3) (h.2 1 2) (h.2 1 3) (h.2 0 1) h.1
  have hz := G.raw_linearPair w i j 1 1 1 1
  have hx := G.raw_linearPair w i j 1 (-1) 1 1
  have hy := G.raw_linearPair w i j 1 1 1 (-1)
  have hxy := G.raw_linearPair w i j 1 (-1) 1 (-1)
  simp only [one_mul,mul_one,neg_one_mul,neg_neg,bitZero_bitOne,← sub_eq_add_neg,
    bitZero_sub_bitOne,raw_const] at hz hx hy hxy
  rw [hz,hx,hy,hxy]
  have he (a b c d r : ℝ) (hle : 4 * |a*d-b*c| ≤ 2 * (r/2) * (a+b+c+d)) :
      |(a-b-c+d) * (a+b+c+d) - (a+b-c-d) * (a-b+c-d)| ≤ r * (a+b+c+d) := by
    rw [show (a-b-c+d) * (a+b+c+d) - (a+b-c-d) * (a-b+c-d) = 4*(a*d-b*c) by ring,
      abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    linarith
  exact he _ _ _ _ _ hp

theorem planeX_nonneg (i j : V) :
    0 ≤ G.raw w (fun ω => planeX (ω i) * planeX (ω j)) := by
  have h := (G.marked_regular i j w).2 0 1
  rw [G.openMatrix_eq w i j] at h
  change 0 ≤ G.raw w (fun ω => planeX (ω i) * planeX (ω j)) / 2 at h
  linarith

end EasyPlane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
