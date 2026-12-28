module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Periodic

/-! Identify the adjacent-charge differences with the actual two
transverse kernels on the periodic cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return

open NonGaussian Threshold StatisticalMechanics
open Susceptibility.Average PhaseDiagram
open PhaseDiagram.XY (evaluation)
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt continuous_tilt mean_shift gap level)
open FixedCenter.Large.Plane (re_points im_points)
open Rotor (X Y continuous_X continuous_Y)
open Current.Field (rotor rotor_spin periodicMixed periodicSine)

variable {V : Type} [Fintype V] [DecidableEq V]

def double (x : V) := unit x + unit x

omit [Fintype V] in
theorem unit_nonneg (x : V) : 0 ≤ unit x := by
  intro y
  change (0:ℤ) ≤ _
  simp only [unit,Pi.single_apply]
  split <;> simp

omit [Fintype V] in
theorem double_nonneg (x : V) : 0 ≤ double x := add_nonneg (unit_nonneg x) (unit_nonneg x)

omit [DecidableEq V] in
theorem mark_add (A B : V → ℤ) : mark (A+B) = mark A * mark B := by
  simp only [mark,XY.Current.integerCharge,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

omit [DecidableEq V] in
theorem mark_sub (A B : V → ℤ) : mark (A-B) = mark A / mark B := by
  rw [sub_eq_add_neg,mark_add,mark_neg,div_eq_mul_inv]

theorem mark_unit (x : V) : mark (unit x) = evaluation x := by
  rw [mark,XY.Current.integerCharge,Finset.prod_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [unit]
  · intro y _ hy
    simp [unit,hy]

theorem mark_double (x : V) : mark (double x) = evaluation x ^ 2 := by
  rw [double,mark_add,mark_unit,sq]

variable {L : Side} {h : ℝ}

theorem one_moment (hh : 0 ≤ h) (x : Cube L) :
    (rotor L hh).read (mark (unit x)) = level (N := 2) betaChi (project L) 0 h := by
  rw [← Row.magnet_one L hh x,Rotor.moment,pow_one,mark_unit]

theorem two_moment (hh : 0 ≤ h) (x : Cube L) :
    (rotor L hh).read (mark (double x)) = gap (N := 2) betaChi (project L) 0 1 h := by
  rw [mark_double]
  exact Field.Trail.periodic_moment hh x

theorem two_difference (hh : 0 ≤ h) (x y : Cube L) :
    ((rotor L hh).read (mark (double x - (unit y + unit y))) -
      (rotor L hh).read (mark (double x + (unit y + unit y)))) / 2 =
      periodicSine L h (y-x) := by
  have hs := Field.Trail.periodic_split hh (y-x)
  rw [← Field.Trail.periodic_neutral hh y x,← Sine.disjoint_shift hh y x,
    Field.Trail.neutral,Field.Trail.disjoint_eq] at hs
  rw [← show double y = unit y + unit y from rfl,← read_neg _ (double x - double y),
    neg_sub,mark_sub,add_comm (double x) (double y),mark_add,mark_double,mark_double]
  linarith only [hs]

theorem mixed_difference (hh : 0 ≤ h) (x y : Cube L) :
    (rotor L hh).read (mark (double x - unit y)) - (rotor L hh).read (mark (double x + unit y)) =
      2 * periodicMixed L h (y-x) := by
  let G (x y : Cube L) (σ : Cube L → Spin 2) := X x σ * Y x σ * Y y σ
  have hg (a b : Cube L) : Continuous (G a b) :=
    ((continuous_X a).mul (continuous_Y a)).mul (continuous_Y b)
  let F (σ : Cube L → Spin 2) := XY.re (XY.points (Cube L) σ x ^ 2 * XY.points (Cube L) σ y)
  have hd (v : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.points (Cube L) σ v :=
    XY.point.continuous.comp (continuous_apply v)
  have hf : Continuous F := XY.continuous_re.comp (((hd x).pow 2).mul (hd y))
  have hi (a : Circle) : XY.im (a * a) = 2 * (XY.re a * XY.im a) := by
    change (a.val * a.val).im = 2 * (a.val.re * a.val.im)
    rw [Complex.mul_im]
    ring
  have he : (fun σ : Cube L → Spin 2 =>
      XY.re ((evaluation x ^ 2 / evaluation y : XY.Charge (Cube L)) (XY.points (Cube L) σ))) =
      fun σ => F σ + 4 * G x y σ := by
    funext σ
    change XY.re (XY.points (Cube L) σ x ^ 2 / XY.points (Cube L) σ y) =
      XY.re (XY.points (Cube L) σ x ^ 2 * XY.points (Cube L) σ y) + 4 * G x y σ
    rw [sq,XY.real_div,XY.real_mul (_ * _) _,hi,re_points,re_points,im_points,im_points]
    unfold G X Y
    ring
  have ht := mean_shift betaChi (project L) 0 h (hg 0 (y-x)) x
  have hs : (fun σ => G 0 (y-x) (torusShift x σ)) = G x y := by
    funext σ
    simp only [G,X,Y,torusShift,add_zero,add_sub_cancel]
  rw [hs] at ht
  rw [mark_sub,mark_add,mark_double,mark_unit,Rotor.read_spin,Rotor.read_spin,rotor_spin,he,
    LayerBridge.Capacity.mean_add _ hf ((hg x y).const_mul 4) (continuous_tilt ..),
    LayerBridge.Capacity.mean_const_mul,ht]
  change LeeYang.mean _ F + 4 * LeeYang.mean _ (G 0 (y-x)) - LeeYang.mean _ F =
    2 * (2 * LeeYang.mean _ (G 0 (y-x)))
  ring

/-! The local discrepancy for the periodic graph. Normalize both
layers by the vacuum partition before comparing to the physical
transverse readings. -/

open Opening (mass exit)
variable {E : Type} [Fintype E] (R : Rotor V E)

/-- Contribution at the observation site, with the original vacuum
normalization of the two independent copies. -/
def arrival (i : V) (A B : V → ℤ) := (∑' n, exit R i A B n) / R.Z 1 ^ 2

theorem arrival_eq (i : V) (A B : V → ℤ) (hA : 0 < R.read (mark A))
    (hB : 0 < R.read (mark B)) :
    arrival R i A B = R.read (mark A) * R.read (mark B) * mass R i A B := by
  have hp := R.Z_pos 1
  rw [arrival,mass,unnormalized_one,unnormalized_one]
  field_simp

theorem periodic_simple (hh : 0 < h) (x y : Cube L) :
    let U := gap (N := 2) betaChi (project L) 0 1 h
    let m := level (N := 2) betaChi (project L) 0 h
    let P := periodicMixed L h (y-x)
    m * P - P ^ 2 / (2*U) ≤ arrival (rotor L hh.le) y (double x) 0 := by
  have hp := read_pos (rotor L hh.le) (fun _ => hh)
  have he := Opening.simple (rotor L hh.le) _ (double_nonneg x) y (hp _)
  dsimp only at he ⊢
  rw [two_moment,one_moment,mixed_difference,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  rw [arrival_eq _ _ _ _ (hp _) (hp _),read_zero,mul_one,two_moment]
  exact he

theorem periodic_reflected (hh : 0 < h) (x y : Cube L) :
    (rotor L hh.le).read (mark (double x + unit y)) * (2 * periodicMixed L h (y-x)) ≤
      arrival (rotor L hh.le) y (double x) (-double x) := by
  have hp := read_pos (rotor L hh.le) (fun _ => hh)
  have he := Opening.reflected (rotor L hh.le) _ (double_nonneg x) y (hp _)
  dsimp only at he
  rw [mixed_difference,div_le_iff₀ (sq_pos_of_pos (hp _)),mul_comm _ (_^2)] at he
  rw [arrival_eq _ _ _ _ (hp _) (hp _),read_neg,← sq]
  exact he

theorem periodic_loss (hh : 0 < h) (x y : Cube L) :
    let U := gap (N := 2) betaChi (project L) 0 1 h
    let m := level (N := 2) betaChi (project L) 0 h
    let P := periodicMixed L h (y-x)
    let K := periodicSine L h (y-x)
    U * K - arrival (rotor L hh.le) y (double x + unit y) (-double x + unit y) ≤
      min (U * K) (2 * P * K / m) := by
  have hp := read_pos (rotor L hh.le) (fun _ => hh)
  have he := Opening.loss (rotor L hh.le) _ (double_nonneg x) y (hp _) (hp _) (hp _)
  have hw : (rotor L hh.le).read (mark (-double x + unit y)) -
      (rotor L hh.le).read (mark (double x + unit y)) = 2 * periodicMixed L h (y-x) := by
    rw [show -double x + unit y = -(double x - unit y) by abel,read_neg,mixed_difference]
  dsimp only at he
  rw [two_moment,one_moment,two_difference,hw,← arrival_eq _ _ _ _ (hp _) (hp _)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return
end
