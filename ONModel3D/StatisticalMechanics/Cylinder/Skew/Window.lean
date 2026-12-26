module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Pressure
import Mathlib.Tactic

/-! Pick an even comparison width between half the diagonal time and the time itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew

open Filter MeasureTheory
open scoped Matrix InnerProductSpace Topology

variable {N L : ℕ+} {P : Type} {k l b r : ℕ}

variable {β P₀ c ε : ℝ}

theorem width_limit : Tendsto (fun L : ℕ+ => (L.val:ℝ)) Shape.widths atTop :=
  (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).mono_left Shape.widths_le

theorem choose_even {Q : ℕ+ → Prop} (hq : ∀ᶠ R in Shape.widths, Q R) (hc : 0 < c) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ p : ℕ, c*L.val ≤ p →
      ∃ R : ℕ+, Even R.val ∧ R.val ≤ p ∧ c*L.val ≤ 2*(R.val:ℝ) ∧ Q R := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (Shape.eventually_width.mp hq)
  filter_upwards [width_limit.eventually (eventually_ge_atTop ((2 * (r.val : ℝ))/c))] with L hL p hp
  have h : 2*r.val ≤ p := by
    have hn : (2:ℝ)*r.val ≤ (p:ℝ) := ((div_le_iff₀ hc).mp hL).trans (by rwa [mul_comm])
    exact_mod_cast hn
  have hr₀ := r.pos
  let R : ℕ+ := ⟨2*(p/2), by omega⟩
  have he : Even R.val := even_two_mul _
  have hrR : r ≤ R := show r.val ≤ 2*(p/2) by omega
  have hpR : p ≤ 2*R.val := show p ≤ 2*(2*(p/2)) by omega
  exact ⟨R, he, show 2*(p/2) ≤ p by omega, hp.trans (by exact_mod_cast hpR), hr R hrR he⟩

theorem lower_correction {X Y s L δ : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hl : s ≤ L)
    (hx : -δ ≤ (X - L^3*P₀)/L) (hy : (Y - s^3*P₀)/s ≤ δ) :
    ∃ P' : ℝ, (Y - s^3*P')/s ≤ 2*δ ∧ L^3*P' ≤ X := by
  have hL := hs.trans_le hl
  refine ⟨P₀ - δ/L^2, ?_, ?_⟩
  · rw [div_le_iff₀ hs]
    have he : s^3*(δ/L^2) ≤ δ*s := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), show s^3*δ = δ*s*s^2 by ring]
      gcongr
    linarith only [(div_le_iff₀ hs).mp hy, he]
  · rw [mul_sub, show L^3*(δ/L^2) = δ*L by field_simp]
    linarith only [(le_div_iff₀ hL).mp hx]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Skew
end
