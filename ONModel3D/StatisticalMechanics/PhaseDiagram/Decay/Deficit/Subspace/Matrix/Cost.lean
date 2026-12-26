module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Count

/-! One uniform cost for the retained frequencies, the remaining rows and the missing gains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset

/-- Uniform loss per slot. Besides the cost of the moment bound, it pays for
one bounded local matrix and for omitting a gain when the side is comparable
with the gap. -/
def loss (A B c : ℝ) := 1 + B + (A+3)*c

variable {A ε b B c : ℝ} {R r k f n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Band

variable (D : Band M k b T l)

def gain (c : ℝ) (e : Fin f) : ℝ := ((D.d e:ℝ)/R)^c

def price (B c : ℝ) (e : Fin f) : ℝ := (r:ℝ)^loss A B c * D.gain c e

theorem price_nonneg (B c : ℝ) (e) : 0 ≤ D.price B c e := by unfold price gain; positivity

theorem price_product (B c : ℝ) :
    ∏ e, D.price B c e = ((r:ℝ)^loss A B c)^f * D.volume^c := by
  rw [D.volume_pow]
  simp only [price, gain, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

theorem inactive (hc : 0 < c) (e) (he : ¬ D.active e) :
    1 ≤ (r:ℝ)^((A+3)*c) * D.gain c e := by
  have hg : (0:ℝ) < M.g := Nat.cast_pos.mpr M.scales.first
  have hd : (0:ℝ) < D.d e := Nat.cast_pos.mpr (D.positive e)
  have hR : (0:ℝ) < R := Nat.cast_pos.mpr M.scales.radius
  have hr : (8:ℝ) ≤ r := by exact_mod_cast (show 8 ≤ r by have := M.scales.order; omega)
  have hg' : (M.g:ℝ) ≤ 8 * D.d e := by exact_mod_cast (not_le.mp he).le
  have h₁ : (R:ℝ) / D.d e ≤ (r:ℝ)^(A+3) := by
    calc _ ≤ ((R:ℝ) / M.g) * 8 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hg]
              nlinarith [mul_le_mul_of_nonneg_left hg' hR.le]
      _ ≤ (r:ℝ)^(A+2)*r := mul_le_mul M.scales.ratio_le hr (by norm_num) (by positivity)
      _ = _ := by rw [← Real.rpow_add_one (by linarith : (r:ℝ) ≠ 0)]; congr 1; ring
  rw [gain, Real.rpow_mul (Nat.cast_nonneg r), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.one_le_rpow (by
    rw [← mul_div_assoc, le_div_iff₀ hR, one_mul]
    exact (div_le_iff₀ hd).mp h₁) hc.le

def selected (t : Fin n → Fin f) := univ.filter fun u => D.active (t u)

def preCost (B c : ℝ) (t : Fin n → Fin f) :=
  ((r:ℝ)^B)^n * ∏ i ∈ D.selected t, ((D.preSide (t i):ℝ)/R)^c

theorem trade (hb : 1 ≤ b) (hc : 0 < c) (hr : 1+9*b ≤ r) (t : Fin n → Fin f) :
    (∏ _i : Fin n, (1+9*b)) * D.preCost B c t ≤ ∏ i, D.price B c (t i) := by
  have hr₁ := cast_one M.scales.r_pos
  have hA := M.scales.large
  have hb₁ : 0 ≤ 1+9*b := by linarith
  rw [preCost, selected, prod_filter,
    show ((r:ℝ)^B)^n = ∏ _ : Fin n, (r:ℝ)^B by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by split <;> positivity) fun i _ => ?_
  have h₀ : (if D.active (t i) then ((D.preSide (t i):ℝ)/R)^c else 1) ≤
      (r:ℝ)^((A+3)*c) * D.gain c (t i) := by
    split_ifs with hi
    · rw [preSide, ite_eq_left hi]
      exact le_mul_of_one_le_left (by positivity)
        (Real.one_le_rpow hr₁ (mul_nonneg (by linarith) hc.le))
    · exact D.inactive hc (t i) hi
  have hp := zero_lt_one.trans_le hr₁
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ (r:ℝ)^B)) (by split <;> positivity) hp.le).trans_eq ?_
  rw [price, loss, Real.rpow_add hp, Real.rpow_add hp 1 B, Real.rpow_one]
  ring

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
