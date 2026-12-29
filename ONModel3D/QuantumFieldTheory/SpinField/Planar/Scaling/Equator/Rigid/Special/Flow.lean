module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Velocity

/-! # Uniform lattice curl bound for prescribed velocities

Each row of one translated potential contributes two first differences
per coordinate. Averaging the curl preserves their common size bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Finset QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward (curl)
open Ward.Blur (triple triple_curl triple_le)
open Stress.Fixed.Construction.Displacement renaming step → unitStep
open Trace.Difference (delta)

variable {n : ℕ}

def flow (H r : ℕ) (x : Fin n → Site) (v : Fin n → Point 2) :=
  curl (Ward.Stream.soft r (tensor H x v))

private theorem atom_difference (H : ℕ) (z : Site) (c : Point 2) (i j k : Fin 3) (y : Site) :
    |delta i (atom H z c j k) y| ≤ 2 * ‖c‖ := by
  have hp : ‖(y + unitStep i - z) - (y - z)‖ ≤ 1 := by
    rw [show y + unitStep i - z - (y - z) = unitStep i by abel]
    exact Contact.axis_norm i
  have hm : ‖(y - z) - (y - unitStep i - z)‖ ≤ 1 := by
    rw [show y - z - (y - unitStep i - z) = unitStep i by abel]
    exact Contact.axis_norm i
  have h : |Contact.flux (H+2) k (y + unitStep i - z) -
      Contact.flux (H+2) k (y - unitStep i - z)| ≤ 8 :=
    (abs_sub_le _ (Contact.flux (H+2) k (y-z)) _).trans
      ((add_le_add (Discrete.Cover.flux_step _ _ hp)
        (Discrete.Cover.flux_step _ _ hm)).trans_eq (by norm_num))
  have hv : |c j| ≤ ‖c‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j
  rw [delta,atom,atom,← mul_sub,abs_mul,abs_div,abs_of_pos (by norm_num : 0 < (4:ℝ))]
  exact (mul_le_mul (div_le_div_of_nonneg_right hv (by norm_num)) h
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem atom_bound (H : ℕ) (z : Site) (c : Point 2) (j : Fin 3) (y : Site) :
    |curl (atom H z c) j y| ≤ 12 * ‖c‖ := by
  rw [curl]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (abs_sub _ _).trans (add_le_add (atom_difference H z c k j k y)
      (atom_difference H z c k k j y))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem flow_bound (H r : ℕ) (x : Fin n → Site) (v : Fin n → Point 2)
    {X : ℝ} (hv : ∀ k, ‖v k‖ ≤ X) (j : Fin 3) (y : Site) :
    |flow H r x v j y| ≤ 12*n*X := by
  have he (u) : |curl (tensor H x v) j u| ≤ 12*n*X := by
    have hu : curl (tensor H x v) j u = ∑ k, curl (atom H (x k) (v k)) j u :=
      Ward.curl_sum (fun k => atom H (x k) (v k)) j u
    rw [hu]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
      (atom_bound H (x k) (v k) j u).trans
        (mul_le_mul_of_nonneg_left (hv k) (by norm_num))).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hb := triple_le (le_refl (3*r)) (y := y) (c := 0)
    (f := curl (tensor H x v) j) (K := 12*n*X) (fun z _ => by
      rw [zero_sub,abs_neg]
      exact he _)
  rw [zero_sub,abs_neg,triple_curl] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
