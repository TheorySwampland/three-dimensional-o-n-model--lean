module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Nested
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A single free-box norm pays for the centered scalar reading in
the full-state Hilbert space and for its high-moment wall prediction.
The centering constant always comes from the full state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open Detect (freeCube)
open Heated.Rigid.Truncate (high high_wall high_pow)
open Synchronous (Reading E)
open Direction (Law moment)
open Reverse (moment_pow moment_mono)
open scoped ENNReal

variable {β C : ℝ} {n s p : ℕ} {V : Reading}

theorem high_smul (β : ℝ) {p : ℕ} (hp : 0 < p) (V : Reading) (s : ℕ) (a : ℝ) :
    high β p (a • V : Reading) s = |a| * high β p V s :=
  Heated.Rigid.Ground.high_smul β s hp a V

theorem high_le (β : ℝ) (hp : 0 < p) (hs : 0 < s) (V : Reading) :
    high β p V s ≤ moment (freeCube β s) p V := by
  apply le_of_pow_le_pow_left₀ hp.ne' (show 0 ≤ moment (freeCube β s) p V from
    ENNReal.toReal_nonneg)
  rw [moment_pow _ _ hp]
  exact high_wall hp hs V.continuous

theorem moment_center (μ ν : Law) (hp : 1 ≤ p) (V : Reading) :
    moment ν p (Line.center μ V) ≤ moment ν p V + |E μ V| := by
  have hi : MemLp V p ν.toMeasure :=
    V.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := lpNorm_sub_le (g := fun _ => E μ V) hi (by exact_mod_cast hp)
  have hp' : 0 < p := hp
  rw [lpNorm_const' (by positivity) (ENNReal.natCast_ne_top p),probReal_univ,
    Real.one_rpow,mul_one,Real.norm_eq_abs] at h
  have he : ⇑(Line.center μ V) = ⇑V - fun _ => E μ V := by
    funext σ
    simp only [Line.center,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one,Pi.sub_apply]
  rw [moment,he]
  exact h

theorem centered_norm (μ : Law) (V : Reading) :
    ‖Line.centered μ V‖ = moment μ 2 (Line.center μ V) := by
  change ‖ContinuousMap.toLp 2 μ.toMeasure ℝ (Line.center μ V)‖ = _
  rw [Lp.norm_def,eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ _)]
  rfl

theorem center_bound_of (h : Moment.Control β n C) (hn : n ≤ s) (hp : 2 ≤ p)
    (hV : DependsOn V (box s : Set Site)) :
    ‖Line.centered (XY.freeState β) V‖ ≤ (2*C) * moment (freeCube β s) p V ∧
    high β p (Line.center (XY.freeState β) V) s ≤ (2*C) * moment (freeCube β s) p V := by
  have hp' : 1 ≤ p := by omega
  have hm := h.expect hn hp' hV
  have hi := h.local_infinite 0 hn hp' hV
  rw [Line.moveBy_zero] at hi
  rw [centered_norm,two_mul,add_mul]
  refine ⟨?_,?_⟩
  · refine (moment_mono _ _ (show (2:ℝ≥0∞) ≤ p by exact_mod_cast hp)).trans ?_
    exact (moment_center _ _ hp' _).trans (add_le_add hi hm)
  · refine (high_le β hp' (h.start.trans hn) _).trans ((moment_center _ _ hp' _).trans ?_)
    exact add_le_add (le_mul_of_one_le_left ENNReal.toReal_nonneg h.cost) hm

/-- The same estimate contracts back to the original unaveraged reading.
The finite reference is a box of radius 4s. -/
theorem center_bound (h : Moment.Control β n C) (hn : n ≤ s) (hp : 2 ≤ p)
    (hV : DependsOn V (box s : Set Site)) :
    ‖Line.centered (XY.freeState β) (average V)‖ ≤ (2*C) * moment (freeCube β s) p V ∧
    high β p (Line.center (XY.freeState β) (average V)) s ≤ (2*C) * moment (freeCube β s) p V := by
  have hμ : moment (freeCube β s) p (average V) ≤ moment (freeCube β s) p V := by
    rw [Moment.freeCube_eq]
    exact moment_le β (by omega) (hV.mono (Finset.coe_subset.mpr
      (QuantumFieldTheory.SpinField.Critical.Cut.box_subset (by omega))))
  have hC := zero_le_one.trans h.cost
  have ht := mul_le_mul_of_nonneg_left hμ (mul_nonneg zero_le_two hC)
  obtain ⟨h₁,h₂⟩ := center_bound_of h hn hp (depends hV)
  exact ⟨h₁.trans ht,h₂.trans ht⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar
end
