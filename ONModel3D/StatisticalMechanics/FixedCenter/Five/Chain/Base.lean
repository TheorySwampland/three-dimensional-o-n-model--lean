module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Slope
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Weight
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableBound

/-! Both angular tilts have log density at most the ordinary log density plus the
uniform single-plane gain bound. The density normalizer can only improve this estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Set MeasureTheory Split Angular Transport
open Moderate.Coupling (tableSum tableSum_pos)
open Moderate.Exchange (tableGain tableGain_le tableRatio one_le_tableRatio)
open Real (log)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J t : E → ℝ} {D τ s : ℝ} {w d : V → ℝ}

omit [DecidableEq V] in
theorem log_base (u v : E → V) (J : E → ℝ) (hd : Box d) (hw : w ∈ Icc 0 d) :
    log (density d (base u v J d) w) = F u v J 0 w + F u v J 0 (d - w) -
      log ((∏ i, d i) * mass d (base u v J d)) := by
  have h := base_weight u v J d
  rw [density, Real.log_div (h.pos w hw).ne' (h.normalizer hd).ne', F, F, Z_zero, Z_zero]
  congr 1
  exact Real.log_mul (tableSum_pos _).ne' (tableSum_pos _).ne'

theorem mass_base_le (h : Network u v J D) (hd : Box d) (t : E → ℝ) :
    mass d (base u v J d) ≤ mass d (plus u v J t d) := by
  have h0 := base_weight u v J d
  have h1 := plus_weight u v h.strength t d
  exact integral_mono
    ((h0.cont.comp (x_cont d)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((h1.cont.comp (x_cont d)).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun q => le_mul_of_one_le_right (h0.pos _ (hd.mem q)).le (one_le_tableRatio h.strength t _)

theorem log_plus_le (h : Network u v J D) (hd : Box d) (hτ : τ ≤ 1)
    (ht : ∀ e, |t e| ≤ τ) (hw : w ∈ Icc 0 d) :
    log (density d (plus u v J t d) w) ≤
      log (density d (base u v J d) w) + D * τ ^ 2 * Fintype.card V := by
  have h0 := base_weight u v J d
  have h1 := plus_weight u v h.strength t d
  have hnorm := Real.log_le_log (h0.normalizer hd) (mul_le_mul_of_nonneg_left
    (mass_base_le h hd t) (Finset.prod_nonneg fun i _ => (hd.pos i).le))
  have hg : log (tableRatio u v J t w) ≤ D * τ ^ 2 * Fintype.card V :=
    tableGain_le h.strength h.degree hτ ht (fun i => (hw.2 i).trans (hd.small i))
  rw [density, density, Real.log_div (h1.pos w hw).ne' (h1.normalizer hd).ne',
    Real.log_div (h0.pos w hw).ne' (h0.normalizer hd).ne']
  unfold plus at *
  rw [Real.log_mul (h0.pos w hw).ne' (zero_lt_one.trans_le (one_le_tableRatio h.strength t w)).ne']
  linarith only [hg, hnorm]

theorem log_minus_le (h : Network u v J D) (hd : Box d) (hτ : τ ≤ 1)
    (ht : ∀ e, |t e| ≤ τ) (hw : w ∈ Icc 0 d) :
    log (density d (minus u v J t d) w) ≤
      log (density d (base u v J d) w) + D * τ ^ 2 * Fintype.card V := by
  have hx := log_plus_le h hd hτ ht
    (show d - w ∈ Icc 0 d from ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩)
  rw [density, mass_minus u v h.strength, minus, density]
  rw [density, density, base_flip] at hx
  exact hx

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
