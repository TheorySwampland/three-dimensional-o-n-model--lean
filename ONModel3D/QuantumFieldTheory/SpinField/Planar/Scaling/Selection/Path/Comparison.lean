module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Weight
import Mathlib.Tactic.Linarith

/-! Along a visit, a common control joins the stationary and moving
tables. Its length and the reference error are measured by the residual
at the initial mesh point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Upper speed on every step, and detection on the steps above the background. -/
structure Motion (l : Filter ℕ) (x : ℕ → E) (w ε : ℕ → ℝ) : Prop where
  near : Tendsto x l (𝓝 0)
  upper : ∃ b ≥ (0 : ℝ), ∀ᶠ i in l, ‖x (i+1) - x i‖ ≤ b * w i
  lower : ∃ c > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖x (i+1) - x i‖

/-- The discrepancy of the two drifts is measured on the entire path.
The table comparison loses the reciprocal of a gap between two weights.
The finite-dimensional drift uses only the last weight. -/
def Table (k : ℕ) (C w d L ρ D : ℝ) (v u : E) : Prop :=
  ∃ (g b : ℝ → E) (H : ℝ → ℝ → ℝ) (B : ℝ),
    g 1 = v ∧ b 1 = u ∧
    IsLUB ((fun t => ‖g t - b t‖) '' Icc (0 : ℝ) 1) D ∧
    (∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (H r) (Icc 0 1)) ∧
    (∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H r t ∧ H r t ≤ B) ∧
    (let S := C * (w ^ 2 + L ^ (k+1)) + C * L * (d + D)
     (∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
       H r t ≤ S + C * d + C * L / (r - s) * (∫ u in (0 : ℝ)..t, H s u)) ∧
     ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - b t‖ ≤ S + ρ * d + C * L * (∫ u in (0 : ℝ)..t, H 1 u))

/-- The residual, path length and discrepancy can vary from step to
step. The Taylor order and the loss constants are fixed along a visit. -/
def Comparison (l : Filter ℕ) (x : ℕ → E) (w : ℕ → ℝ) (f : E → E) : Prop :=
  ∃ (k : ℕ) (δ C K : ℝ) (d L ρ D : ℕ → ℝ),
    0 < δ ∧ 1 < δ * (k + 1 : ℝ) ∧ 0 ≤ C ∧ 0 < K ∧ Tendsto ρ l (𝓝 0) ∧
    (∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ K * ‖f (x i)‖) ∧
    (∀ᶠ i in l, 0 ≤ L i ∧ L i ≤ C * d i ^ δ) ∧
    ∀ᶠ i in l, Table k C (w i) (d i) (L i) (ρ i) (D i) (x (i+1) - x i) (f (x i))

theorem Comparison.drift {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {f : E → E}
    (h : Comparison l x w f) (hm : Motion l x w ε) (hf : ContinuousAt f 0) (hz : f 0 = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i) :
    ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ), Drift l x w ε f c b := by
  obtain ⟨k, δ, C, K, d, L, ρ, D, hδ, hk, hC, hK, hρ, hd, hl, he⟩ := h
  obtain ⟨b, hb, hu⟩ := hm.upper
  obtain ⟨c, hc, hv⟩ := hm.lower
  have ht := (hf.tendsto.comp hm.near).norm.const_mul K
  rw [hz, norm_zero, mul_zero] at ht
  have hd₀ : Tendsto d l (𝓝 0) :=
    squeeze_zero' (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2) ht
  have hshort := ((hd₀.rpow_const (Or.inr hδ.le)).const_mul C).const_mul C
  rw [Real.zero_rpow hδ.ne', mul_zero, mul_zero] at hshort
  have hC' : C ≤ 2 * C + 8 * C ^ 2 := by linarith only [hC, sq_nonneg C]
  have hstep : Drift l x w ε f c b := by
    refine Drift.of_comparison (L := L) (D := D) hm.near hf hz hw hn hu hv
      hδ hk (hC.trans hC') hK hρ hd ?_ ?_
    · filter_upwards [hd, hl] with i hi hi'
      exact ⟨hi'.1, hi'.2.trans (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hi.1 _))⟩
    filter_upwards [hd, hl, he, hshort.eventually_le_const (by norm_num : (0:ℝ) < 1 / 16)]
      with i hi hi' h hi''
    obtain ⟨g, b, H, B, hg, hb, hD, hH, hB, hh⟩ := h
    have hs := (mul_le_mul_of_nonneg_left hi'.2 hC).trans hi''
    simpa only [hg, hb] using Drift.table_discrepancy hC hi.1 hi'.1 hs hD hH hB hh
  exact ⟨c, hc, b, hb, hstep⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
