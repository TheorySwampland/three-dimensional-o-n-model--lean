module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening

/-! Consequences of the common loop comparison for one prescribed
charge. All three inequalities refer to the mass carried to a field
edge, with no continuation past that edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening

open StatisticalMechanics Susceptibility.Average

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

private theorem simple_bound {U V W m X : ℝ} (hu : 0 < U)
    (hx : (V/U * (W/U - m) + m * (m - V/U)) / 2 ≤ X) :
    m * ((W-V)/2) - ((W-V)/2)^2 / (2*U) ≤ U * X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hu.le)
  field_simp
  linarith only [sq_nonneg (2*U*m-V-W)]

theorem simple (P : V → ℤ) (hp : 0 ≤ P) (i : V) (hu : 0 < R.read (mark P)) :
    let U := R.read (mark P)
    let m := R.read (mark (unit i))
    let D := (R.read (mark (P-unit i)) - R.read (mark (P+unit i))) / 2
    m * D - D^2 / (2*U) ≤ U * mass R i P 0 := by
  intro U m D
  have h0 : 0 < R.read (mark 0) := by rw [read_zero]; exact zero_lt_one
  rw [mass_eq R i P 0 hp hu h0]
  refine simple_bound (V := R.read (mark (P+unit i))) (W := R.read (mark (P-unit i))) hu ?_
  have he := branch R i P 0 hu h0
  simpa only [upper,lower,zero_add,zero_sub,read_zero,read_neg,div_one,m] using he

theorem reflected (P : V → ℤ) (hp : 0 ≤ P) (i : V) (hu : 0 < R.read (mark P)) :
    let U := R.read (mark P)
    let V₁ := R.read (mark (P+unit i))
    let W := R.read (mark (P-unit i))
    V₁ * (W - V₁) / U ^ 2 ≤ mass R i P (-P) := by
  intro U V₁ W
  have hn : 0 < R.read (mark (-P)) := by rwa [read_neg]
  rw [mass_eq R i P (-P) ((neg_nonpos.mpr hp).trans hp) hu hn]
  refine le_trans (le_of_eq ?_) (branch R i P (-P) hu hn)
  simp only [upper,lower,show -P + unit i = -(P-unit i) by abel,
    show -P - unit i = -(P+unit i) by abel,read_neg,U,V₁,W]
  field_simp
  ring

private theorem loss_bound {U V W m X L : ℝ}
    (hm : 0 < m) (hw : 0 < W) (hv : 0 ≤ V) (hv' : V ≤ U*m)
    (hw' : U*m ≤ W) (hl : 0 ≤ L) (hx : 0 ≤ X)
    (he : V / W * U * L ≤ V * W * X) :
    U * L - V * W * X ≤ min (U * L) ((W - V) * L / m) := by
  refine le_min (sub_le_self _ (by positivity)) ((sub_le_sub_left he _).trans ?_)
  rw [show U * L - V / W * U * L = (W - V) * L * U / W by field_simp,
    div_le_div_iff₀ hw hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left hw' (mul_nonneg (sub_nonneg.mpr (hv'.trans hw')) hl)

theorem loss (P : V → ℤ) (hp : 0 ≤ P) (i : V)
    (hv : 0 < R.read (mark (P + unit i))) (hw : 0 < R.read (mark (-P + unit i)))
    (hm : 0 < R.read (mark (unit i))) :
    let U := R.read (mark P)
    let m := R.read (mark (unit i))
    let V₁ := R.read (mark (P + unit i))
    let W := R.read (mark (-P + unit i))
    let L := (R.read (mark (P - (unit i + unit i))) -
      R.read (mark (P + (unit i + unit i)))) / 2
    U * L - V₁ * W * mass R i (P+unit i) (-P+unit i) ≤ min (U*L) ((W-V₁)*L/m) := by
  intro U m V₁ W L
  have hi : 0 ≤ unit i := by
    intro y
    change (0:ℤ) ≤ _
    simp only [unit,Pi.single_apply]
    split <;> simp
  have ha := charge_split R P _ hp hi
  have hb := charge_split R P _ hp (add_nonneg hi hi)
  have hW : U*m ≤ W := by
    unfold W
    rw [show -P + unit i = -(P - unit i) by abel,read_neg]
    exact ha.2
  have hl : 0 ≤ L := div_nonneg (sub_nonneg.mpr (hb.1.trans hb.2)) zero_le_two
  exact loss_bound hm hw hv.le ha.1 hW hl (mass_nonneg R i _ _
    (add_le_add ((neg_nonpos.mpr hp).trans hp) le_rfl)) (crossing R P hp i hv hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening
