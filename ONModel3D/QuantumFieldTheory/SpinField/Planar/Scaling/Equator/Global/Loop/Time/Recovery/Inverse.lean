module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Scale.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Cost
public import UniqueCFT.Selection.PotentialBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cost of the absolute value of the smoothed signal implies a
signed estimate on all raw subintervals at once. The test is dilated
by the cube root of the loss rate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open MeasureTheory Set Real Filter
open UniqueCFT.Selection UniqueCFT.Selection.Loop

def Signed (t : ℕ → ℝ) (γ : ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop,
    ∀ a b : ℝ, -A ≤ a → a ≤ b → b ≤ A →
      |∫ y in a..b, f j (t i+y)| ≤ C * exp (-(γ/3)*j)

variable {α γ D : ℝ} {t : ℕ → ℝ} {f : ℕ → ℝ → ℝ}

private theorem constant {C K γ : ℝ} (D : ℝ) (j : ℕ) :
    2 * (C / exp (-(γ/3)*j)^2) * (K * exp (-γ*j)) + 2*D*exp (-(γ/3)*j) =
      (2*C*K+2*D)*exp (-(γ/3)*j) := by
  have he : exp (-γ*j) = exp (-(γ/3)*j)^3 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he]
  field_simp

theorem signed (ha : 0 < α) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hm : ∀ j, Measurable (f j)) (hc : ∀ j, ∃ g, Continuous g ∧ ∀ x : ℝ, |f j x| ≤ g x)
    (hw : ∀ j x, Weighted α (f j) x) (hd : ∀ j s, -D ≤ f j s)
    (h : Cost t γ (fun j x => |smooth α (f j) x|)) : Signed t γ f := by
  obtain ⟨φ,hφ,_,_,hp,_⟩ := TimeTest.exists_small zero_lt_one
  obtain ⟨C,hC,hψ⟩ := correction ha hφ
  intro A hA
  obtain ⟨K,hK,hg⟩ := h.upper (-(A+2)) (A+2) (by linarith)
  refine ⟨2*C*K+2*D,by positivity,?_⟩
  filter_upwards [hg] with j hj
  have hτ : exp (-(γ/3)*j) ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _))⟩
  obtain ⟨g,hg,hfg⟩ := hc j
  filter_upwards [hj] with i hi a b hab₁ hab hab₂
  let H (u : ℝ) := f j (t i+u)
  have hH : Measurable H := (hm _).comp (measurable_const.add measurable_id')
  have hG : Continuous (fun u => g (t i+u)) :=
    hg.comp (continuous_const.add continuous_id')
  have hr (u v) : IntervalIntegrable H volume u v := by
    apply intervalIntegrable_iff.mpr
    have h := intervalIntegrable_iff.mp
      (hG.intervalIntegrable (μ := volume) u v)
    refine h.mono' hH.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hfg _
  have hx (x : ℝ) : Weighted α H x := by
    simpa only [Weighted,H,add_assoc] using hw j (t i+x)
  have hb : (∫ s in -(A+2)..A+2, |smooth α H s|) ≤ K*exp (-γ*j) := by
    simpa only [smooth,H,add_assoc] using hi
  refine (inverse ha hτ hab hab₁ hab₂ hH ⟨_,hG,fun u => hfg _⟩ hx hφ hp
    hC (hψ _ hτ) (by positivity) hb hD (fun u => hd _ _) hr).trans_eq ?_
  exact constant D j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
