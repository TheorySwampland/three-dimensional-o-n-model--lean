module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Longitudinal
public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Moment
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Injective
import Mathlib.Tactic

/-! A deficit of the second harmonic either costs a longitudinal
fluctuation or forces the separating test above its Gibbs bound. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open Filter MeasureTheory PhaseDiagram
open Typical (cube)
open Selected (Size)

variable {N : ℕ+} {β u ε : ℝ} {P : ℕ} {F : C(Spin N, ℝ)}

theorem upper (hf : Below β F u) (he : 0 < ε) :
    ∃ C c t : ℝ, 0 < C ∧ 0 < c ∧ 0 < t ∧ ∀ {P : ℕ} {L a b d : ℕ+}, Size P L a b d →
      ∀ h : ℝ, 0 ≤ h → h ≤ t → ∀ n : ℕ, 1 ≤ n → n ≤ L.val →
        (Ghost.law N β (High.box a b d) h).real
          {σ | (u + 2*ε) * (n:ℝ)^3 ≤ ∑ i ∈ (cube n).image (High.box a b d), F (σ i)} ≤
            C * Real.exp (-c * n) := by
  obtain ⟨t,ht,K,hK⟩ := state_bound hf he
  refine ⟨Real.exp ((t*ε)*K),t*ε,t,Real.exp_pos _,mul_pos ht he,ht,?_⟩
  intro P L a b d hs h hh hh' n hn hw
  rw [← Real.exp_add]
  rcases le_total n K with hk | hk
  · refine measureReal_le_one.trans (Real.one_le_exp ?_)
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact mul_nonneg (mul_pos ht he).le (sub_nonneg.mpr (Nat.cast_le.mpr hk))
  have hu := hK n hk hn a b d (hw.trans hs.la) (hw.trans hs.lb) (hw.trans hs.ld) h hh hh'
  refine (event (ε := ε) hn (Selected.cube_inj hs hw) F ht hu.le).trans
    (Real.exp_le_exp.mpr ?_)
  have hn' : (n:ℝ) ≤ (n:ℝ)^3 := le_self_pow₀ (by exact_mod_cast hn) (by decide)
  exact (mul_le_mul_of_nonpos_left hn' (neg_nonpos.mpr (mul_pos ht he).le)).trans
    (le_add_of_nonneg_left (by positivity))

theorem lower_of_longitudinal (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    {j : Fin N} (hj : j ≠ 0) (hl : Longitudinal N β P) : Lower j β P := by
  obtain ⟨q,θ,hq,hθ,hs⟩ := separator hβ hm j hj
  obtain ⟨C,c,t,hC,hc,ht,hu⟩ := upper hs (mul_pos hθ hq)
  obtain ⟨B,b,t',hB,hb,ht',hl'⟩ := hl _ (mul_pos hθ hq)
  refine ⟨q,B+C,min b c,min t' t,hq,add_pos hB hC,lt_min hb hc,lt_min ht' ht,?_⟩
  filter_upwards [hl'] with L hL a l d hr h hh hh' n hn hw hV
  obtain ⟨hh₁,hh₂⟩ := le_min_iff.mp hh'
  refine combine hB.le hC.le ?_ (hL a l d hr h hh hh₁ n hn hw hV)
    (hu hr h hh hh₂ n hn (width hw))
  intro σ hσ
  refine or_iff_not_imp_left.mpr fun hx => ?_
  simp only [Set.mem_ofPred_eq] at hσ hx ⊢
  simp only [probe, ContinuousMap.coe_mk, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [lt_of_not_ge hx, mul_le_mul_of_nonneg_left hσ hθ.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
