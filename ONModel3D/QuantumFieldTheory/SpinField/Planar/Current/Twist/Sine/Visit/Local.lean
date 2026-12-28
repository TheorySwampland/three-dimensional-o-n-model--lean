module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Geometry

/-! The empty-box comparison is sufficient at every fresh entrance,
with the same constants for all inspected prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)


open NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open Current.Field (rotor magnet)
open Row (ball factor volume single)

variable {P : Side} {h m K X C δ : ℝ} {L t : ℕ}

theorem local_entry (hh : 0 < h) (ht : 1 ≤ t)
    (hm : 0 ≤ m) (hm' : level (N := 2) betaChi (project P) 0 h ≤ m)
    (hw : (t:ℝ)^3 * h * m ≤ 2) (hK : 0 ≤ K) (hX : 0 < X)
    (h₁ : factor L * K * m * 2 ≤ C * h * X)
    (h₂ : factor L * K * m^2 * (volume L * (t:ℝ)^3) ≤ δ * X)
    (hs : single P hh.le L t m K X) :
    Entry (rotor P hh.le) (ball t) (ball ((L+1)*t)) (1+C) δ := by
  let R := rotor P hh.le
  intro z x hx he q hq n
  let A := ball (P := P) (L*t) z
  let S := ball (P := P) ((L+1)*t) z
  have hd : 0 < factor L := Real.exp_pos _
  have hA : A ⊆ S := Row.ball_mono z (Nat.mul_le_mul_right t (Nat.le_succ L))
  have hu (y : Cube P) : R.moment y 1 ≤ m := (Row.magnet_one P hh.le y).le.trans hm'
  have hv := Row.ball_size (L := L) ht z
  have ht' : Real.exp (∑ y ∈ A, R.f y * R.moment y 1) ≤ factor L := by
    apply Real.exp_le_exp.mpr
    refine (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hu y) hh.le)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hA)).trans hv)
      (mul_nonneg hh.le hm)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hw (Row.volume_pos L).le]
  have hr : ∀ r, 0 ≤ r → r ≤ 1 → R.Z r ≤ factor L * (Row.hole R A).Z r := by
    intro r _ hr
    exact (Row.fill_Z R A hr).trans
      (mul_le_mul_of_nonneg_right ht' ((Row.hole R A).Z_pos r).le)
  have hc := Row.price (R := R) hX hd.le hK hm h₁
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans h₂)
    (fun _ => rfl) hu hq (hs z x hx he q hq n)
  have ha : Row.mass R A x q ≤ Row.mass R S x q := by
    rw [Row.mass_eq,Row.mass_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA
      (fun _ _ _ => Row.endpoint_nonneg R hq.1 _ _)
  refine (Row.restore hr (ball t z) n x hq.1 hq.2.1).trans ((add_le_add ha hc).trans_eq ?_)
  change Row.mass R S x q + (C * Row.mass R S x q + δ * R.M x q) =
    (1+C) * Row.mass R S x q + δ * R.M x q
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
