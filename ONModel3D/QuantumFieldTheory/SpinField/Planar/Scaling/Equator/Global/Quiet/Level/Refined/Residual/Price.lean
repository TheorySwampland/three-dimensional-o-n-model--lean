module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Residual.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a single disk the cost of the four entropy terms is
uniform over the normalized combinations. This bound applies to
the actual vectors, including the two off-diagonal tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.PulseWord.Algebra
open Read.Mix (direction norm_direction direction_unit direction_smul)
open Corner.Mix (Admissible reading_unit reading_mono reading_nonneg reading_smul Together)
open Form (Triple Domain conditional information)
open Blend (fee)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {x y z v Ω : H}
    {a b t r J K C : ℝ}

open Corner.Approx (Rate)
local notation "R" => Corner.Mix.reading

def expense (C : ℝ) := |∫ t in Ioi (0:ℝ), Dual.majorant (|C| *(1+log 64)) t|

theorem expense_nonneg (C : ℝ) : 0 ≤ expense C := abs_nonneg _

theorem relative (p : Prepares M Ω x C) (hm : Approximable M) (hC : 1 ≤ C)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) : Admissible M x Ω ∧ R M x Ω ≤ expense C := by
  have h : Rate M x Ω := by
    refine ⟨C,zero_lt_one.trans_le hC,fun n hn => ?_⟩
    obtain ⟨Y,hY,hu,he⟩ := p n hn
    exact ⟨Y,hY,hu.trans (exp_le_exp.mpr (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)),he⟩
  refine ⟨(h.ready hm hΩ).1,?_⟩
  rw [reading_unit hx]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  change ‖∫ t in Ioi (0:ℝ), UniqueCFT.Entropy.Kosaki.integrand
    (UniqueCFT.Entropy.Pressure.Approximation.value M Ω x) t‖ ≤ expense C
  refine (norm_integral_le_of_norm_le (Dual.integrable_majorant (|C| *(1+log 64))) ?_).trans
    (le_abs_self _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact Dual.prepared_bound hΩ hx p ht

theorem unit_fee (a : Admissible M x Ω) (hi : join (join D A) B ≤ M)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hl : R M x Ω ≤ expense C)
    (hJ : 0 ≤ J) (hh : chargeAt x D (join D A) B ≤ ENNReal.ofReal J) :
    Domain D A B x Ω ∧ |fee D A B Ω x| ≤ J+2*expense C := by
  refine ⟨⟨a.mono hΩ hi,fun _ => ?_⟩,?_⟩
  · rw [direction_unit hx]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hq (N : VonNeumannAlgebra H) (hs : N ≤ join (join D A) B) :=
    And.intro (reading_nonneg N x hΩ) ((reading_mono a hΩ (hs.trans hi)).trans hl)
  have h₁ := hq _ (le_join_left ..)
  have h₂ := hq _ (join_le.mpr ⟨(le_join_left D A).trans (le_join_left ..),le_join_right ..⟩)
  have h₃ := hq D ((le_join_left ..).trans (le_join_left ..))
  have h₄ := hq _ le_rfl
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hJ] at hc
  rw [fee,conditional,information,direction_unit hx,hx,one_pow,one_mul,abs_le]
  have h₀ : 0 ≤ (chargeAt x D (join D A) B).toReal := ENNReal.toReal_nonneg
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₀,hc,hJ]

theorem price (h : Admits x z v) (p : Prepares M Ω (direction v) C)
    (hm : Approximable M) (hi : join (join D A) B ≤ M)
    (hC : 1 ≤ C) (hΩ : ‖Ω‖ = 1) (hJ : 0 ≤ J)
    (hh : chargeAt (direction v) D (join D A) B ≤ ENNReal.ofReal J) :
    Domain D A B v Ω ∧ |fee D A B Ω v| ≤ 9*(J+2*expense C) := by
  have hn := norm_direction h.ne
  obtain ⟨ha,hb⟩ := relative p hm hC hΩ hn
  obtain ⟨hd,he⟩ := unit_fee ha hi hΩ hn hb hJ hh
  have hi' := norm_pos_iff.mpr h.ne
  have hv : (‖v‖:ℂ) • direction v = v :=
    smul_inv_smul₀ (by exact_mod_cast hi'.ne') v
  have hy := scale hd hi'
  rw [hv] at hy
  refine ⟨hy,?_⟩
  have hl := homogeneous D A B Ω (direction v) hi'
  rw [hv] at hl
  rw [hl,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul ((pow_le_pow_left₀ hi'.le h.upper 2).trans_eq (by norm_num)) he
    (abs_nonneg _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Residual
