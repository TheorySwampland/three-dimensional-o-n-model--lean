module

public import ONModel3D.StatisticalMechanics.Susceptibility.Layer.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Pay the deep contribution over the full box, but charge the
boundary contribution only to the retained part of the plate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer

open Finset
open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side)
open Critical (pointDecayConstant)
open Planar.Scaling.Endpoint (layer mirror)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent card_adjacent)
open Moment (X)
open Mask (G density amplitude edge retained)

variable {R : ℕ} {p : Site → ℝ} {C : ℝ}

def Controls (C : ℝ) (R : ℕ) (p : Site → ℝ) : Prop :=
  ∀ e : Side, ∀ x ∈ box R, let d := layer R e x + 1
    80*d < R → X d / ((R:ℝ)^4 * (d:ℝ)^2) ≤ C * Mask.weight R p x

def factor (C : ℝ) := pointDecayConstant ^ 2 * 80 ^ 3 + pointDecayConstant ^ 2 * slope * C

theorem factor_nonneg (hc : 0 ≤ C) : 0 ≤ factor C :=
  add_nonneg (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg _) slope_pos.le) hc)

def major (R : ℕ) (p : Site → ℝ) (x : Site) :=
  density R ^ 2 * G x + amplitude R ^ 2 * Mask.weight R p x

theorem weight_nonneg (R : ℕ) (hp : 0 ≤ p) (x : Site) : 0 ≤ Mask.weight R p x :=
  mul_nonneg (hp _) (sum_nonneg fun y _ => mul_nonneg (hp y) (G_nonneg _))

theorem edge_bound (hR : 16 ≤ R) (hp : 0 ≤ p) (hc : 0 ≤ C) (hw : Controls C R p)
    (e : Side) {x y : Site} (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    edge R e x y ≤ factor C * major R p x := by
  have ha : 0 ≤ density R ^ 2 * G x := mul_nonneg (sq_nonneg _) (G_nonneg _)
  have hb : 0 ≤ amplitude R ^ 2 * Mask.weight R p x :=
    mul_nonneg (sq_nonneg _) (weight_nonneg R hp x)
  have hs := slope_pos
  rcases lt_or_ge (80 * (layer R e x + 1)) R with h|h
  · calc
      _ ≤ _ := shallow_edge hR e hx hy h
      _ ≤ pointDecayConstant ^ 2 * slope * (amplitude R ^ 2 * (C * Mask.weight R p x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw e x hx h) (sq_nonneg _)) (by positivity)
      _ = pointDecayConstant ^ 2 * slope * C * (amplitude R ^ 2 * Mask.weight R p x) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
        (le_add_of_nonneg_left ha) hb (factor_nonneg hc)
  · exact (deep_edge (by omega) e hx hy h).trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right hb) ha (factor_nonneg hc))

def total (R : ℕ) (p : Site → ℝ) (S : Finset Site) :=
  density R ^ 2 * X R + amplitude R ^ 2 * retained R p S

theorem total_lower (R : ℕ) (hp : 0 ≤ p) (S : Finset Site) :
    density R ^ 2 ≤ total R p S :=
  le_add_of_le_of_nonneg (le_mul_of_one_le_right (sq_nonneg _) (X_one R))
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => weight_nonneg R hp x))

theorem major_sum (R : ℕ) (hp : 0 ≤ p) (S : Finset Site) :
    (∑ x ∈ box R ∩ S, major R p x) ≤ total R p S := by
  have hG : (∑ x ∈ box R ∩ S, G x) ≤ X R :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => G_nonneg _)
  have hw : (∑ x ∈ box R ∩ S, Mask.weight R p x) ≤ retained R p S :=
    sum_le_sum_of_subset_of_nonneg
      (inter_subset_inter (Critical.Cut.box_subset (show R ≤ 2*R by omega)) Subset.rfl)
      (fun _ _ _ => weight_nonneg R hp _)
  simp only [major, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hG (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hw (sq_nonneg _))

theorem face (hR : 16 ≤ R) (hp : 0 ≤ p) (hc : 0 ≤ C) (hw : Controls C R p)
    (S : Finset Site) (e : Side) :
    G (sink R) * G (mirror R e 0) + (∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, edge R e x y) ≤
      (pointDecayConstant ^ 2 + 6 * factor C) * total R p S := by
  have hf := factor_nonneg hc
  rw [add_mul]
  refine add_le_add ((source_leg (by omega) e).trans
    (mul_le_mul_of_nonneg_left (total_lower R hp S) (sq_nonneg _))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (major_sum R hp S) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hm : 0 ≤ major R p x := add_nonneg (mul_nonneg (sq_nonneg _) (G_nonneg _))
    (mul_nonneg (sq_nonneg _) (weight_nonneg R hp _))
  calc
    _ ≤ ∑ _y ∈ adjacent x, factor C * major R p x :=
      sum_le_sum fun _ hy => edge_bound hR hp hc hw e (mem_inter.mp hx).1 hy
    _ = ((adjacent x).card : ℝ) * factor C * major R p x := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_adjacent x) hf) hm

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer
end
