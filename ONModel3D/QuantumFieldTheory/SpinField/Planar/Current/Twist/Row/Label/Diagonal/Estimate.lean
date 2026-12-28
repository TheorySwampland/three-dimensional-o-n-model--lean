module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Count

/-! The six-point exchange controls the background of a double
mark by an ordinary two-point function. Reciprocity then supplies
the forward lower bound without requiring separation of the two
test legs from one another. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four four_nonneg)

def slope (K : ℝ) := cap K + cap K ^ 2
def price (K : ℝ) := slope K * (1 + K * loss K)

variable {K g b : ℝ}

theorem slope_pos (hk : 1 ≤ K) : 0 < slope K :=
  add_pos_of_pos_of_nonneg (cap_pos hk) (sq_nonneg _)

theorem price_pos (hk : 1 ≤ K) : 0 < price K :=
  mul_pos (slope_pos hk) (add_pos one_pos (mul_pos (zero_lt_one.trans_le hk) (loss_pos hk)))

private theorem cross {X A B F T : ℝ}
    (hk : 1 ≤ K) (ha : 0 ≤ A) (ht : 0 ≤ T)
    (h : X ≤ A * F + B * T) (hu : F ≤ cap K * g)
    (hb : B ≤ cap K * A) (hv : T ≤ cap K * g) : X ≤ slope K * A * g := by
  have hr := cap_pos hk
  refine (h.trans (add_le_add (mul_le_mul_of_nonneg_left hu ha)
    (mul_le_mul hb hv ht (mul_nonneg hr.le ha)))).trans_eq ?_
  unfold slope
  ring

private theorem scale {U A Z : ℝ} (hk : 1 ≤ K) (hg : 0 < g)
    (hu : 0 < U) (hz : g ≤ Z) (h : b * A ≤ loss K * U) :
    slope K * A * g * (K * g * b) + U * (slope K * Z * g) ≤
      U * (price K * Z) * g := by
  have hr := slope_pos hk
  have hl := loss_pos hk
  have hp := zero_lt_one.trans_le hk
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ slope K * K * g^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ slope K * K * g * loss K * U by positivity)
  unfold price
  linarith only [h₁,h₂]

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {y v i a z : I}

theorem source_upper (hk : 1 ≤ K) (hg : 0 < g)
    (hi : q i = 1) (hv : q v = 1) (ha : q a = 1) (hz : q z = 1)
    (hu : 0 < four G y v i i q) (hy : b * response G q y i ≤ loss K * four G y v i i q)
    (hl : g ≤ response G q v i) (hvi : response G q v i ≤ K * g)
    (hai : response G q a i ≤ K * g) (hza : g ≤ response G q z a)
    (hzv : response G q z v ≤ cap K * g)
    (hyz : response G q y z ≤ cap K * response G q y i)
    (hva : four G v a i i q ≤ K * g * b) :
    kernel G q (source y v i) a z ≤ price K * response G q z a := by
  have hkg := mul_le_mul_of_nonneg_right (cap_lower hk) hg.le
  have h₁ : four G y v i z q ≤ slope K * response G q y i * g :=
    cross hk (response_nonneg ..) (response_nonneg ..)
      (Jump.wick G q y v i z) hzv hyz ((response_comm ..).trans_le (hvi.trans hkg))
  have h₂ : four G v a i z q ≤ slope K * response G q z a * g := by
    have hw := Jump.wick G q v a i z
    rw [mul_comm (response G q v i)] at hw
    exact cross hk (response_nonneg ..) (response_nonneg ..) hw
      (hvi.trans hkg) (((response_comm ..).trans_le hzv).trans
        (mul_le_mul_of_nonneg_left hza (cap_pos hk).le))
      ((response_comm ..).trans_le (hai.trans hkg))
  apply le_of_mul_le_mul_left _ hu
  apply le_of_mul_le_mul_right _ hg
  rw [source_six hi hv hu ha hz]
  exact (mul_le_mul_of_nonneg_left hl (six_nonneg ..)).trans
    ((Label.exchange G q y v i z a).trans ((add_le_add
      (mul_le_mul h₁ hva (four_nonneg ..) ((four_nonneg ..).trans h₁))
      (mul_le_mul_of_nonneg_left h₂ hu.le)).trans (scale hk hg hu hza hy)))

omit [DecidableEq I] in
theorem kernel_lower {p : Charge I} (hp : 0 < fourier G.charge (G.weaken q) p)
    (hk : 1 ≤ K) (hg : 0 < g) (ha : q a = 1) (hz : q z = 1)
    (hza : g ≤ response G q z a)
    (hu : kernel G q p a z ≤ price K * response G q z a) :
    g / price K ≤ kernel G q p z a := by
  have hr := hg.trans_le hza
  rw [div_le_iff₀ (price_pos hk)]
  apply le_of_mul_le_mul_right _ hr
  refine (mul_le_mul_of_nonneg_right hza hr.le).trans ?_
  rw [← sq, mul_assoc]
  exact (reciprocal G q p hp hz ha).trans
    (mul_le_mul_of_nonneg_left hu (kernel_nonneg ..))

theorem reverse_upper (hk : 1 ≤ K) (hg : 0 < g) (hi : q i = 1)
    (ha : q a = 1) (hz : q z = 1) (hy : 0 < response G q y i)
    (hza : g ≤ response G q z a) (hzi : response G q z i ≤ K * g)
    (hya : response G q y a ≤ cap K * response G q y i) :
    kernel G q (evaluation i / evaluation y) a z ≤ slope K * response G q z a := by
  have hr := cap_pos hk
  have hp := hk.trans (cap_lower hk)
  have hs : response G q z i ≤ cap K * response G q z a :=
    hzi.trans (mul_le_mul (cap_lower hk) hza hg.le hr.le)
  apply le_of_mul_le_mul_left _ hy
  rw [reverse_four hi hy ha hz]
  have hw := Jump.wick G q z y i a
  rw [response_comm G q a y, response_comm G q i y] at hw
  have ht := hw.trans (add_le_add
    (mul_le_mul hs hya (response_nonneg ..) (mul_nonneg hr.le (response_nonneg ..)))
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (response_nonneg ..) hp) hy.le))
  exact ht.trans_eq (by unfold slope; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
