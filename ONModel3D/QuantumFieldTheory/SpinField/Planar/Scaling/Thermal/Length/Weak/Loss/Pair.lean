module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Route
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! At the first visit to the field, the external field label
cancels exactly. A visit to the opposite ordinary label can instead be
rejoined in the graph with the field deleted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal

namespace Loss

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {p q : I → ℝ} {b j : I}

private theorem cancel (hp : 0 ≤ p) (j i k : I) :
    Sector.residual G p (Pi.single i 1 + Pi.single j 1) (Pi.single k 1 + Pi.single j 1) =
      response G p j j * response G p i k := by
  rw [response_self G hp]
  simp only [Sector.residual_eq, Sector.ratePower_add, XY.Current.ratePower_single,
    Function.comp_apply, pow_one, XY.Current.monomial_mul, XY.Current.monomial_single,
    mul_div_mul_right_eq_div,response]
  calc
    _ = (Real.sqrt (p j))^2 * (Real.sqrt (p i)*Real.sqrt (p k) *
      fourier G.charge (G.weaken p) (evaluation i / evaluation k)) := by ring
    _ = _ := by rw [Real.sq_sqrt (hp _)]

theorem two_pair (p : I → ℝ) (a b i j : I) :
    2 * (response G p a b * response G p i j) ≤
      Sector.residual G p (Pi.single i 1 + Pi.single a 1) (Pi.single b 1 + Pi.single j 1) +
      Sector.residual G p (Pi.single j 1 + Pi.single a 1) (Pi.single b 1 + Pi.single i 1) := by
  have h := XY.Current.fourier_product_lower G.charge (G.weaken_nonneg p)
    (evaluation a / evaluation b) (evaluation i / evaluation j)
  rw [XY.Current.fourier_product,div_mul_div_comm,mul_comm (evaluation a),
    div_div_div_eq,mul_comm (evaluation a)] at h
  have hh := mul_le_mul_of_nonneg_left h
    (show 0 ≤ Real.sqrt (p a)*Real.sqrt (p b)*(Real.sqrt (p i)*Real.sqrt (p j)) by positivity)
  simp only [Sector.residual_eq,Sector.ratePower_add,XY.Current.ratePower_single,
    Function.comp_apply,XY.Current.monomial_mul,XY.Current.monomial_single,pow_one,response]
  linarith only [hh]

def after (p : I → ℝ) (a b i j : I) : ℝ≥0∞ :=
  enter G p a (· = b) (fun k r =>
    ENNReal.ofReal (response G r k b) * ENNReal.ofReal (response G r i j))

theorem after_le (hp : 0 ≤ p) (a b i j : I) : after G p a b i j ≤
    ENNReal.ofReal (response G p i j) * ENNReal.ofReal (response G p a b) := by
  rw [← end_mass G hp a b,← enter_mul G _
    (F := fun k r => ENNReal.ofReal (response G r k b))
    (fun k => (continuous_response G k b).measurable.ennreal_ofReal)]
  exact enter_mono G hp fun k _ r _ hu _ => (mul_comm _ _).le.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (response_mono G hu _ _)) _)

theorem after_finite (hp : 0 ≤ p) (a b i j : I) : after G p a b i j ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (after_le G hp a b i j)

theorem first_pair (hp : 0 ≤ p) (hq : 0 ≤ q) (hQ : q ≤ 1) (ht : ∀ y, y ≠ b → q y = 1)
    (a i j : I) :
    ENNReal.ofReal (Sector.residual G p (Pi.single i 1 + Pi.single a 1)
      (Pi.single b 1 + Pi.single j 1)) ≤
      after G p a b i j + ENNReal.ofReal (response G p i b) * ENNReal.ofReal (response G (q*p) a j) := by
  have hn (y : I) (hy : (Pi.single b 1 + Pi.single j 1 : I → ℕ) y ≠ 0) :
      y = b ∨ y = j := by
    by_contra! h
    exact hy (by simp [Pi.single_eq_of_ne h.1,Pi.single_eq_of_ne h.2])
  let F (k : I) (r : I → ℝ) := ENNReal.ofReal (response G r k j)
  have hm (k : I) : Measurable (F k) := (continuous_response G k j).measurable.ennreal_ofReal
  rw [← rejoin G hp _ _ hn,← end_mass G (mul_nonneg hq hp),← enter_mul G _ hm,after]
  refine split G (A := (· = b)) (B := (· = j)) hp hq hQ ht
    (fun k => (hm k).const_mul _) ?_ ?_
  · rintro k rfl r hr _ _
    rw [add_comm (Pi.single k 1 : I → ℕ) (Pi.single j 1), cancel G hr,
      ENNReal.ofReal_mul (response_nonneg ..)]
  · rintro k rfl h r hr hu _
    unfold F
    rw [cancel G hr,response_self G hr,response_self G (mul_nonneg hq hr),
      Pi.mul_apply,ht k h,one_mul,mul_comm (r k),ENNReal.ofReal_mul (response_nonneg ..)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (response_mono G hu _ _)) _

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
