module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Join disjoint portions of the same bridge clock in quadratic
mean. No independence, reordering or second copy of the bridge
is needed for the disjoint windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian.Bridge Current.Twist.Row.Label StatisticalMechanics.PhaseDiagram

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (P : Site → I) (x v : I)
    {A B W : ℝ} {S : Finset Site}

theorem triangle (T : Finset Site) (ha : 0 < A) (hb : 0 < B)
    (h₁ : second G 1 (S ∩ T) P x v ≤ A ^ 2 * W)
    (h₂ : second G 1 (S \ T) P x v ≤ B ^ 2 * W) :
    second G 1 S P x v ≤ (A + B) ^ 2 * W := by
  let X := clock 1 (S ∩ T) P
  let Y := clock 1 (S \ T) P
  let Z := clock 1 S P
  have hX : Continuous X := continuous_clock ..
  have hY : Continuous Y := continuous_clock ..
  have hZ : Continuous Z := continuous_clock ..
  have hc (r : I → ℝ) : Z r = X r + Y r :=
    (Finset.sum_inter_add_sum_sdiff S T (fun z => (1 : I → ℝ) (P z) - r (P z))).symm
  have he : Chain.see G 1 x v (fun r => A * B * Z r ^ 2) ≤
      Chain.see G 1 x v (fun r => (A + B) * (B * X r ^ 2 + A * Y r ^ 2)) := by
    apply Chain.see_mono G zero_le_one x v
      (continuous_const.mul (hZ.pow 2))
      (continuous_const.mul ((continuous_const.mul (hX.pow 2)).add (continuous_const.mul (hY.pow 2))))
    intro r _ _
    change A * B * Z r ^ 2 ≤ (A + B) * (B * X r ^ 2 + A * Y r ^ 2)
    rw [hc]
    linarith only [sq_nonneg (B * X r - A * Y r)]
  have hx : Continuous (fun r => B * X r ^ 2) := continuous_const.mul (hX.pow 2)
  have hy : Continuous (fun r => A * Y r ^ 2) := continuous_const.mul (hY.pow 2)
  rw [Chain.see_mul, Chain.see_mul, Moment.see_add G x v zero_le_one hx hy,
    Chain.see_mul, Chain.see_mul] at he
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ hb.le) (mul_le_mul_of_nonneg_left h₂ ha.le))
      (add_pos ha hb).le).trans_eq (by ring))

theorem initial (hs : S ⊆ box 1) : second G 1 S P x v ≤ 27 ^ 2 * response G 1 x v := by
  refine le_trans ?_ ((Chain.see_const G zero_le_one x v ((27 : ℝ)^2)).trans
    (mul_comm _ _)).le
  apply Chain.see_mono G zero_le_one x v ((continuous_clock 1 S P).pow 2) continuous_const
  intro r hr hu
  have hl : 0 ≤ clock 1 S P r := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hu _)
  refine pow_le_pow_left₀ hl ?_ _
  have he : (S.card : ℝ) ≤ 27 := (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    (by norm_num [Pressure.box_card])
  have hb : clock 1 S P r ≤ ∑ _ ∈ S, (1 : ℝ) :=
    Finset.sum_le_sum fun z _ => sub_le_self _ (hr (P z))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hb
  exact hb.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
