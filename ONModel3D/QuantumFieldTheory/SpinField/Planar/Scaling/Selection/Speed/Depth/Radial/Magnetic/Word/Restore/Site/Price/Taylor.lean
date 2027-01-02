module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Program
import Mathlib.Tactic.Positivity

/-! At every requested order, the terminal table comparison absorbs the additional geometric factor before the truncation order is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

variable (h : Program l a D t z L B K c H)

include h in
theorem Program.bound (ha : PositiveScale l a) (R : ℕ) :
    ∀ᶠ m in atTop, (fun i => (∑ j ∈ range (m+1), (t i).term j) - (t i).prediction)
      =O[l] fun i => a i ^ R := by
  have h₂ : 1 ≤ 2*B := one_le_mul_of_one_le_of_one_le one_le_two h.one
  obtain ⟨b,hb⟩ := cost ha h₂ h.length H
  let N := b + 2*R + 3
  filter_upwards [eventually_ge_atTop N,h.variation (3*N+1)] with m hm hv
  apply IsBigO.of_bound (m+86:ℝ)
  filter_upwards [hb,h.actual,h.stationary,h.moment m (6*N),h.moment m (4*m),extra_power ha hv,
    ha.pos,ha.large,ha.zero.eventually_le_const (by norm_num : (0:ℝ) < (1/100)^2)]
    with i hl hq hp h₁ h₀ he hs hw hu
  have hh := hp.second (mul_nonneg h.globalCost (zero_le_one.trans hw)) hq
  have hs' := sqrt_pos.mpr hs
  have hu' := sqrt_le_iff.mpr ⟨by norm_num,hu⟩
  have hv' : (t i).variation m ≤ (√(a i))^(6*N) := by
    rwa [show 6*N = 2*(3*N) by omega,pow_mul,sq_sqrt hs.le]
  have hm' (d : ℕ) (hd : (t i).moment m (√(a i))⁻¹ d * a i ≤ 1) :
      (t i).moment m (√(a i))⁻¹ d ≤ ((√(a i))⁻¹)^2 := by
    rwa [inv_pow,sq_sqrt hs.le,← one_div (a i),le_div_iff₀ hs]
  have ht := Table.polynomial (R := 2*R) hh hs' hu' hl (le_refl N) (hm.trans (Nat.le_succ _))
    hv' (hm' _ h₁) (hm' _ h₀)
  rw [pow_mul,sq_sqrt hs.le] at ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (pow_nonneg hs.le _)]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
