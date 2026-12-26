module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Outer.Rate
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Pressure.Result

/-! Take dyadic copies for a general on-site test, using the surface estimate of the six-plane proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large (prismMap action side target uniform torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Outer (Table weak strong fourth)
open Five.Path (gap radial)

variable {N : ℕ+} {a b c d : Fin N} {β t q : ℝ}

abbrev Site (n M : ℕ) := ZMod n × ZMod M × ZMod M

def scalar (β : ℝ) (F : Spin N → ℝ) (s : ℝ) (n M : ℕ) [NeZero n] [NeZero M] :=
  Real.log (mean (action β (prismMap n M)) (fun σ : Site n M → Spin N =>
    Real.exp (s * ∑ x, F (σ x))))

theorem on_prism {F : Spin N → ℝ} (hβ : 0 ≤ β) (h : Harmonic.Upper β q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ᶠ k in atTop, ∀ᶠ m in atTop,
        scalar β F s (side m) (side k) ≤
          C * s ^ q * Fintype.card (Site (side m) (side k)) := by
  obtain ⟨C,hC,hP⟩ := h.log_bound
  refine ⟨C+1,by positivity,fun s hs hs1 => ?_⟩
  have hy : 0 < s ^ q := Real.rpow_pos_of_pos hs _
  have hl : Tendsto (fun k : ℕ => 12 * β / (2:ℝ)^(k+2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
  obtain ⟨k, hk, hk'⟩ := ((hP s hs hs1).and (hl.eventually (gt_mem_nhds hy))).exists
  have hd := Large.dvd_side (show 0 < 2^(k+2) by positivity)
  filter_upwards [hd] with j hj
  filter_upwards [hd] with m hm
  obtain ⟨S⟩ := Moderate.Closure.exists_tiling (dvd_of_mul_left_dvd hm) (dvd_of_mul_left_dvd hj)
  let Φ := fun x => s * F x
  have hΦ : Continuous Φ := continuous_const.mul h.1
  have h1 := S.log_mean_le hβ hΦ
  simp only [Φ, ← Finset.mul_sum] at h1
  have hB : (0:ℝ) < (2:ℝ)^(k+2) := by positivity
  have hc : (Fintype.card (DyadicTorus k) : ℝ) = ((2:ℝ)^(k+2))^3 := by
    simp [ZMod.card]
  rw [hc] at hk
  have h2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (Fintype.card S.Copy))
  have h3 := (div_lt_iff₀ hB).mp hk'
  have h4 := mul_le_mul_of_nonneg_right h3.le
    (by positivity : 0 ≤ ((2:ℝ)^(k+2))^2 * Fintype.card S.Copy)
  have he : (Fintype.card (Site (side m) (side j)) : ℝ) = side m * (side j:ℝ)^2 := by
    simp only [Site,Fintype.card_prod,ZMod.card]
    push_cast
    ring
  rw [he,← S.card_eq]
  unfold Harmonic.moment at h2
  refine h1.trans ?_
  linarith only [h2, h4]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism
end
