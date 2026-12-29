module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Window.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Table

/-! Sum both endpoint windows with their original normalization.
A uniform price containing the square of the axial two-point function
loses exactly that factor when both windows are averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse

open NonGaussian StatisticalMechanics.PhaseDiagram Scaling.Record
open Current.Twist.Row.Aperture.Saving
open NonGaussian.Threshold (axial)
open scoped ENNReal


abbrev ReadingPair (N : ℕ) := Cell N × Cell N → Cell N × Cell N → ℝ≥0∞

variable {V : Contact.Annulus} {N j : ℕ} {x y : Site} {F H : ReadingPair N} {a b : ℝ}

structure Average (τ : Length.Band) (V : Contact.Annulus) (j : ℕ) (x y : Site) (F : ReadingPair N)
    (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : mean (XY.freeState τ) V N j x y F ≤ ENNReal.ofReal a

namespace Average

variable {τ : Length.Band}
local notation "ν" => XY.freeState τ

theorem mono (hf : Average τ V j x y F a)
    (h : ∀ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x, ∀ W ∈ Current.Twist.Row.Aperture.Saving.ends V N j y, H U W ≤ F U W) :
    Average τ V j x y H a :=
  ⟨hf.nonneg,(mul_le_mul_right (Finset.sum_le_sum fun U hU =>
    Finset.sum_le_sum (h U hU)) _).trans hf.bound⟩

theorem add (hf : Average τ V j x y F a) (hh : Average τ V j x y H b) :
    Average τ V j x y (fun U W => F U W + H U W) (a+b) := by
  refine ⟨add_nonneg hf.nonneg hh.nonneg,?_⟩
  rw [ENNReal.ofReal_add hf.nonneg hh.nonneg]
  refine le_trans (le_of_eq ?_) (add_le_add hf.bound hh.bound)
  simp only [mean,Finset.sum_add_distrib,mul_add]

theorem scale (hf : Average τ V j x y F a) (hb : 0 ≤ b) :
    Average τ V j x y (fun U W => ENNReal.ofReal b * F U W) (b*a) := by
  refine ⟨mul_nonneg hb hf.nonneg,?_⟩
  rw [ENNReal.ofReal_mul hb]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hf.bound _)
  simp only [mean,← Finset.mul_sum]
  exact mul_left_comm ..

theorem two {f : Bool → ReadingPair N} (h : ∀ i, Average τ V j x y (f i) a) :
    Average τ V j x y (fun U W => ∑ i : Bool, f i U W) (2*a) := by
  simp only [Fintype.sum_bool,two_mul]
  exact (h true).add (h false)

theorem endpoints (V : Contact.Annulus) (x : Site) (N j : ℕ) :
    ((Current.Twist.Row.Aperture.Saving.ends V N j x).card : ℝ) ≤ (Contact.window j).card := by
  rw [Current.Twist.Row.Aperture.Saving.ends,Contact.window,Finset.card_product,Finset.card_product,
    Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul Current.Twist.Row.Aperture.Saving.Window.rim_card Current.Twist.Row.Aperture.Saving.Window.rim_card (by positivity) (by positivity)

theorem constant (ha : 0 ≤ a)
    (h : ∀ U ∈ Current.Twist.Row.Aperture.Saving.ends V N j x, ∀ W ∈ Current.Twist.Row.Aperture.Saving.ends V N j y,
      F U W ≤ ENNReal.ofReal (a * axial ν (2^j)^2)) : Average τ V j x y F a := by
  refine ⟨ha,?_⟩
  have hu := unit_pos τ j
  have hg := (Length.Return.Active.band τ).axial_pos (2^j)
  have hc := pos_of_mul_pos_left (inv_pos.mp hu) hg.le
  refine (mul_le_mul_right (Finset.sum_le_sum fun U hU => Finset.sum_le_sum (h U hU))
    (ENNReal.ofReal (Contact.unit ν j)^2)).trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow hu.le,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (endpoints V x N j) (mul_le_mul_of_nonneg_right (endpoints V y N j)
      (by positivity)) (by positivity) hc.le) (sq_nonneg _)).trans_eq ?_
  rw [Contact.unit]
  field_simp

end Average

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
end
