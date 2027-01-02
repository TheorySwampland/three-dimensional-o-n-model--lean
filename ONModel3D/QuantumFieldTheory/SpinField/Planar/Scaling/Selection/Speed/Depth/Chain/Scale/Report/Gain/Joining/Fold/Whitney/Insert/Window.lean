module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a square central cutoff and finitely many distant marks at one lower visit. The same geometry will be used again one time later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1200000

open Filter Asymptotics Finset Real
open Meet (PositiveScale depth lower_depth window)
open Meet.Weight (actual)
open Lag.Recenter (Span)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {g : Filter ℕ} {w J : ℕ → ℝ} {b : ℕ}
    {s j : σ → ℕ} {S : ℕ → ℕ}

open Critical Reference Network
open Lag (sites marks)
open Lag.Panel (covers length_bound sites_mono)
open Actual.Ancestor.Shift.Scale (radius)
open scoped Classical

def Fits (w : ℕ → ℝ) (S : ℕ → ℕ) (b t j : ℕ) (u : List Signal.Mark) : Prop :=
  u.length ≤ b ∧ window w t ^ 2 ≤ (j^2:ℕ) ∧ ((j^2:ℕ):ℝ) ≤ window w t ^ 3 ∧
  ∃ n ≤ Actual.Ancestor.Shift.Scale.radius w b t, n ≤ S t ∧ n ≤ S (t+1) ∧ j^2 ≤ n ∧ sites j u ⊆ box n

theorem fitted {ι : Type} (F : Flow.Frame ι) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hS : J ≤ fun t => (Actual.Integrability.cap S t:ℝ))
    {t i : σ → ℕ} (ht : Tendsto t f g) (hj : Tendsto j f atTop)
    (hi : ∀ᶠ u in f, 4*i u ≤ j u) {D : ℕ}
    (h : ∀ᶠ u in f, window w (t u) ≤ (j u:ℝ) ∧ (j u:ℝ) ≤ D*window w (t u)) :
    ∃ B, ∀ᶠ u in f, ∀ k, Fits w S B (t u) (j u) (marks F (i u) (j u) k) := by
  obtain ⟨c,hc⟩ := covers F (l := atTop) (j := id) tendsto_id 0
  let B := max (Lag.Panel.length F) (c*D)
  refine ⟨B,?_⟩
  filter_upwards [ht.eventually (capacity hw hJ hS B),hj.eventually hc,hi,h,
    ht.eventually hw.large,(hw.window_top.comp ht).eventually_ge_atTop ((D:ℝ)^2)]
    with u hN h₀ h₁ h₂ h₃ h₄ k
  have hn := h₀ (i u) h₁
  dsimp only [id] at hn
  obtain ⟨hl,hr,_,_,hp⟩ := hn
  have hv := le_trans hr (Nat.ceil_mono (Real.exp_le_exp.mpr
    (show (c:ℝ)*j u ≤ B*window w (t u) by
      refine (mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg c)).trans ?_
      rw [← mul_assoc,← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..)) (zero_le_one.trans h₃))))
  refine ⟨(length_bound F _ _ _).trans (le_max_left ..),?_,?_,_,hv,?_,?_,?_,?_⟩
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (zero_le_one.trans h₃) h₂.1 _
  · rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂.2 _).trans ?_
    rw [mul_pow,pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
  · simpa [move] using hv.trans (hN 0 (by decide))
  · simpa only [move_one] using hv.trans (hN 1 (by decide))
  · exact (Nat.pow_le_pow_left (Nat.le_succ (j u)) 2).trans hl
  · exact (sites_mono (Nat.le_succ (j u))).trans (hp k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
