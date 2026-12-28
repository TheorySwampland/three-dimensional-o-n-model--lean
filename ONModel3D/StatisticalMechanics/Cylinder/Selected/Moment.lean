module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Index
import Mathlib.Tactic

/-! Zero-field lower bound and a uniform positive interval for the extensive tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open Typical (moment coefficient fluctuation cube cube_nonempty)
open Rect (large)

theorem lower (hN : 2 ≤ N.val) (hβ : 0 < β) (P : ℕ) (hε : 0 < ε) :
    ∀ᶠ i : Rect P in large P, spontaneousMagnetization N β ^ 2 - ε < moment N β i.p 0 := by
  obtain ⟨k,hk,hk'⟩ := Typical.fixed_scale N β P (half_pos hε)
  have hV : Tendsto (fun i : Rect P => |(0 : ℝ)| / Fintype.card i.T) (large P) (𝓝 0) := by
    simp only [abs_zero, zero_div]
    exact tendsto_const_nhds
  have hd := Typical.lower (s := fun _ => 0) (p := Rect.p) hN hβ hV Rect.injective
    (half_pos hε) _ (cube_nonempty hk)
  have hf := (((Rect.fluctuation_limit (P := P)).const_mul ((P:ℝ)+1)).const_add
    ((4+2*(P:ℝ)) / √k)).const_mul (6 * coefficient N β)
  rw [mul_zero, add_zero] at hf
  filter_upwards [hd, Rect.width.eventually (eventually_ge_atTop k),
    hf.eventually (gt_mem_nhds hk')] with i hdi hki hfi
  have hq := estimate N hβ i.size 0 hk hki
  change spontaneousMagnetization N β ^ 2 - ε < moment N β (High.box i.a i.b i.d) 0
  dsimp only [Rect.p, Rect.T] at hdi hfi
  linarith only [hdi, hq, hfi]

theorem upper (N : ℕ+) (β : ℝ) (P : ℕ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : Rect P in large P, moment N β i.p (δ * Fintype.card i.T) <
      spontaneousMagnetization N β ^ 2 + ε := by
  let l := large P ×ˢ 𝓝 (0:ℝ)
  let s (u : Rect P × ℝ) := u.2 * Fintype.card u.1.T
  have hs : Tendsto (fun u : Rect P × ℝ => |s u| / Fintype.card u.1.T) l (𝓝 0) := by
    have ha : Tendsto (fun u : Rect P × ℝ => |u.2|) l (𝓝 0) := by
      simpa only [abs_zero] using
        (tendsto_snd : Tendsto (fun u : Rect P × ℝ => u.2) l (𝓝 0)).abs
    refine ha.congr fun u => ?_
    have hu : 0 < (Fintype.card u.1.T : ℝ) := by positivity
    unfold s
    rw [abs_mul, abs_of_pos hu, mul_div_cancel_right₀ _ hu.ne']
  have ht := Typical.upper (s := s) (p := fun u : Rect P × ℝ => u.1.p)
    N β hs (fun S => tendsto_fst.eventually (Rect.injective S)) hε
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp ht
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (show {v | B v} ∈ 𝓝 (0 : ℝ) from hB)
  have hv : B (δ / 2) := hδ' (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  exact ⟨δ/2,half_pos hδ,hA.mono fun _ hi => h hi hv⟩

theorem radius (N : ℕ+) (β : ℝ) (P : ℕ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : Rect P in large P,
      (torusLaw N β i.p).toMeasure.real
        {σ | spontaneousMagnetization N β ^ 2 + ε ≤ ‖torusMean σ‖^2} ≤
          Real.exp (-c * Fintype.card i.T) := by
  obtain ⟨δ,hδ,h⟩ := upper N β P (half_pos hε)
  refine ⟨δ * (ε/2), by positivity, h.mono fun i hi => ?_⟩
  rw [neg_mul]
  apply Typical.event (δ * Fintype.card i.T)
  intro σ hσ
  change spontaneousMagnetization N β ^ 2 + ε ≤ ‖torusMean σ‖^2 at hσ
  rw [Typical.source, mul_right_comm δ (ε/2), ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi, hσ]) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
