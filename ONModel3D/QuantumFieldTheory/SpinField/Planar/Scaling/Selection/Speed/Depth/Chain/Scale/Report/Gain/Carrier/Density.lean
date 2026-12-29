module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Inside
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite interior log density is stable under adjoining any further
exterior letters. The right-hand side is the deviation from conditional
independence in the same finite sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Meet.Reading (project positive)
open Meet.Taylor (loss table)
open Real (log)
open scoped Classical

variable {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ : ℝ} {W V S : Finset Site}

private theorem log_charge {a b D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : |log (a/b)| ≤ D) {k : ℕ} (hk : 0 < k) :
    a * |log (a/b)|^k ≤ (2+D)^k * |a-b| := by
  have hD : 0 ≤ D := (abs_nonneg _).trans h
  have h₁ := (Meet.Taylor.log_contrast ha hb).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h) (abs_nonneg _))
  rw [Meet.contrast,abs_div,abs_of_pos (add_pos ha hb),← mul_div_assoc,
    le_div_iff₀ (add_pos ha hb),mul_comm |log (a/b)|] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le)
    (abs_nonneg _)).trans h₁
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ',pow_succ',← mul_assoc]
  exact (mul_le_mul h₂ (pow_le_pow_left₀ (abs_nonneg _) (h.trans
    (le_add_of_nonneg_left zero_le_two)) n) (by positivity) (by positivity)).trans_eq (by ring)

def splice (p : Letters A) (h : W ⊆ V) (S : Finset Site) (x : ↥V → A) :=
  entries p (V \ S) (project sdiff_subset x) * inside p W S (project h x)

theorem density_charge (hκ : 0 < κ) (hp : Lower p κ) (h : W ⊆ V) (hS : S ⊆ W)
    (x : ↥V → A) {k : ℕ} (hk : 0 < k) :
    entries p V x * |log (inside p V S x) - log (inside p W S (project h x))| ^ k ≤
      loss κ S ^ k * |entries p V x - splice p h S x| := by
  have ha := positive hp hκ V x
  have hb := positive hp hκ (V \ S) (project sdiff_subset x)
  have hc : 0 < inside p W S (project h x) :=
    (pow_pos hκ _).trans_le (inside_bounds hκ hp hS _).1
  have hd := log_inside_sub hκ hp (hS.trans h) x hS (project h x)
  have he : log (inside p V S x) - log (inside p W S (project h x)) =
      log (entries p V x / splice p h S x) := by
    have hp' : 0 < inside p V S x := div_pos ha hb
    rw [← Real.log_div hp'.ne' hc.ne',splice]
    unfold inside
    rw [div_div]
  rw [he] at hd ⊢
  exact log_charge ha (mul_pos hb hc) hd hk

variable [Fintype A]

def discrepancy (p : Letters A) (h : W ⊆ V) (S : Finset Site) :=
  ∑ x, |entries p V x - splice p h S x|

theorem density_moment (hκ : 0 < κ) (hp : Lower p κ) (h : W ⊆ V) (hS : S ⊆ W)
    {k : ℕ} (hk : 0 < k) :
    (table p (positive hp hκ) V).mean
      (fun x => |log (inside p V S x) - log (inside p W S (project h x))| ^ k) ≤
      loss κ S ^ k * discrepancy p h S := by
  rw [discrepancy,mul_sum]
  exact sum_le_sum fun x _ => density_charge hκ hp h hS x hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
