module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Draw

/-! An upper bound for the ordinary time drawn at selected first
entrances. The early contribution and the continuation after
the common exit use the same exceptional set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Twist.Row.Jump (normal normal_pos factor mean)
open Twist.Row.Region (graph place position)
open Scaling.Thermal.Length.Weak (ghost erase)
open Scaling.Thermal.Length.Weak.Choose (collect)
open scoped ENNReal

private theorem budget {C M A Y N Γ K R : ℝ}
    (hc : 0 ≤ C) (hy : 0 ≤ Y) (hN : 0 ≤ N) (hg : 0 < Γ) (hk : 1 ≤ K)
    (hm : 1 ≤ M * Γ) (ha : 1 + M + 2*C ≤ A) (hr : R ≤ C * Γ * Y) :
    ENNReal.ofReal (N * ((Γ+1)*Y + R)) + ENNReal.ofReal N * ENNReal.ofReal (C*K*Γ*Y) ≤
      ENNReal.ofReal (A*K*N*Γ*Y) := by
  have h₀ : 0 < M := pos_of_mul_pos_left (zero_lt_one.trans_le hm) hg.le
  have h₁ := zero_le_one.trans hk
  have h₂ : (Γ+1)*Y + R ≤ (1+M+C)*Γ*Y := by
    refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) hy) hr).trans_eq ?_
    ring
  have h₃ : 1+M+C ≤ (1+M+C)*K := le_mul_of_one_le_right (by positivity) hk
  have h₄ : (Γ+1)*Y + R ≤ (1+M+C)*K*Γ*Y :=
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ hg.le) hy)
  rw [← ENNReal.ofReal_mul hN]
  refine (add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h₄ hN)) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha h₁) hN) hg.le) hy))

variable {P : Side} {o y : Cube P} {S : Finset (Cube P)} {Q : Option (Cube P) → ℝ}
    {h ε C M U A : ℝ} {s t n L B : ℕ} {E : Finset Site}

theorem upper {hh : 0 ≤ h} (hq : 0 ≤ Q) (hq' : Q ≤ 1)
    (ht : 1 ≤ t) (hs : 7*t ≤ s) (hn : 1 ≤ n) (hL : 1 ≤ L) (hu : n*(8*t) ≤ s)
    (hp : 2*(3*s) < P.val)
    (hU : 343 * factor L ≤ U) (he : Volume.Estimate C U B s t o (Q ∘ some) y)
    (hc : 0 ≤ C) (hm : 1 ≤ M * Volume.unit t) (ha : 1 + M + 2*C ≤ A)
    (hE : E ⊆ Weak.region s t) (hE' : (E.card:ℝ) ≤ (s:ℝ)^3 * U / ((s:ℝ)/t)^B)
    {d : (Option (Cube P) → ℝ) → ℝ} (hd : Measurable d) (hd' : Antitone d) (ε : ℝ) :
    let W := ghost (graph P) S hh
    let D := gate d ε Q (some ∘ place o) s t E
    let Y := mean (graph P) (Q ∘ some) (place o) (box (3*s)) y
    collect (graph P) S hh (position o) y Q s t n L (debit W Q none D (some ∘ place o) s t) ≤
      ENNReal.ofReal (A * ((s:ℝ)/t)^Volume.power * normal s t * Volume.unit t *
        ((box (3*s)).card * Y)) := by
  intro W D Y
  have hs' : 1 ≤ s := by omega
  have hi : Set.InjOn (place o) (Weak.region s t : Set Site) := by
    intro x hx z hz h
    rw [← Twist.Row.Region.position_place hp o (Weak.region_subset hs hx),h,
      Twist.Row.Region.position_place hp o (Weak.region_subset hs hz)]
  have hk := fun b => after (S := S) (hh := hh) (position o) b hq ht hs hn hL hu hU he
  refine (draw (place o) W (position o) y hq hq' ht hs hE hi hd hd' ε hk).trans ?_
  rw [initial_erased _ _ _ S hh ht hs' hq E,sum_eq_mean]
  have hy : 0 ≤ Y := div_nonneg (Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..)
    (Nat.cast_nonneg _)
  have hK : 1 ≤ (s:ℝ)/t :=
    (one_le_div (Nat.cast_pos.mpr ht)).mpr (Nat.cast_le.mpr (by omega))
  exact budget hc (mul_nonneg (Nat.cast_nonneg _) hy) (normal_pos hs' t).le
    (Volume.unit_pos ht) (Real.one_le_rpow hK (by norm_num [Volume.power])) hm ha
    (he.small E (hE.trans (Weak.region_subset hs)) hE')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
