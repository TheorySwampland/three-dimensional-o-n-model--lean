module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail.Trial
import Mathlib.Tactic

/-! The two-probe estimate for the actual independent pendant readings.
The torus size is taken after fixing the small parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail

open Filter MeasureTheory LeeYang PhaseDiagram Moderate
open Record (lattice readings reading outcomeLaw Outcome)
open Five.Harmonic (second continuous_second)
open scoped Topology

variable {N : ℕ+} {a b : Fin N} {β s h u α : ℝ} {k : ℕ}
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

theorem small_shift (w : Pressure.Window β a b k u s h) (hu : u ≤ 1 / 8) :
    (h+s)^2 ≤ u ^ (16:ℝ) := by
  have hs : h+s ≤ 2 * u ^ (16:ℝ) := by linarith only [w.width_le, w.hle hu]
  have hx := (decrease w.pos w.small (by norm_num : (1:ℝ) ≤ 16))
  rw [Real.rpow_one] at hx
  refine (pow_le_pow_left₀ (add_nonneg w.hpos.le w.plane) hs 2).trans ?_
  nlinarith only [hx.trans hu, Real.rpow_pos_of_pos w.pos (16:ℝ)]

theorem gain_second (hab : a ≠ b) {A : ℝ} (hβ : 0 < β)
    (hA : 0 < A) (hcmp : Group.Comparison β a b A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℝ}, 0 < u → u ≤ 1/8 →
      ∀ᶠ k in atTop, ∀ {s h : ℝ}, Pressure.Window β a b k u s h →
        ∀ {α : ℝ}, α ∈ Set.Icc (1.72:ℝ) 2 → level β a b k s h ≤ 2 * u ^ α →
          gain (lattice β a b k s h) (outcomeLaw a b (u ^ (8.8 + 2*α)))
            (reading hab s h) (second a b) ≤
            Fintype.card (DyadicTorus k) * (B * u ^ (4.65 + 2*α)) := by
  obtain ⟨C, hC, hcontrols⟩ := Group.exists_controls hab hβ hA hcmp
  obtain ⟨e, D, _, he', he, hD, hl⟩ := Record.exists_exponent (N := N) (A := Outcome a b)
    hC (Real.exp_pos (-6)) Record.bottom_le Record.one_le_toll 7
  have he0 : 0.495 ≤ e := by norm_num at he; linarith only [he]
  refine ⟨finalCost C D, finalCost_nonneg hC hD, ?_⟩
  intro u hu hu'
  have hu1 : u ≤ 1 := hu'.trans (by norm_num)
  filter_upwards [hcontrols hu hu' (Real.rpow_pos_of_pos hu (16:ℝ)),
    eventually_scale hu hu1 (by norm_num : (0:ℝ) ≤ 4.65),
    eventually_scale hu hu1 (by norm_num : (0:ℝ) ≤ 5.15),
    eventually_scale hu hu1 (by norm_num : (0:ℝ) ≤ 3.1)] with k hc h₀ h₁ h₂ s h w α ha hm
  let p := u ^ (8.8 + 2*α)
  have hp : 0 ≤ p := Real.rpow_nonneg hu.le _
  have hp' : p ≤ 1 := Real.rpow_le_one hu.le hu1 (by linarith only [ha.1])
  have := Record.outcome_probability (a := a) (b := b) hp hp'
  have hs := Record.fair_sign (a := a) (b := b) hp hp'
  have hreg := hc w ha hm
  have ht : Trial (lattice β a b k s h) (outcomeLaw a b p) (readings hab) (second a b)
      Record.sign C D ((h+s)^2) e u α :=
    ⟨hu, hu1, ha, hreg, hC, hD, sq_nonneg _, small_shift w hu', hs, he0, he',
      hl k _ _ _ _ _ _ (by positivity) (sq_nonneg _) hreg.regular hs⟩
  exact ht.final h₀.some h₁.some h₂.some
    (ordinary (Record.kernel_reading hab w.plane w.sle w.hpos.le w.upper hp hp')
      (Record.bottom_le_reading hab w.plane w.sle w.hpos.le w.upper)
      (Record.sparse_reading hab w.plane w.sle w.hpos.le w.upper hp hp') _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Detail
end
