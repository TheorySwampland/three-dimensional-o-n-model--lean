module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Approx.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace a vector by a commutant preparation in differences of
relative entropy readings. A compensating vector on each side makes
the sums of the states equal. The two compensations and both labels
cost arbitrarily little on the largest algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx

open Filter MeasureTheory Set
open Level.Relative
open Corner.Mix
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t C D : ℝ}
    {Y V : H →L[ℂ] H}

private theorem decompose (M : VonNeumannAlgebra H) (y z : H) (ht : 0 < t) :
    Together M (y+z) ((t:ℂ) • y - ((t⁻¹:ℝ):ℂ) • z)
      ((Real.sqrt (1+t^2):ℂ) • y) ((Real.sqrt (1+(t⁻¹)^2):ℂ) • z) := by
  intro a _
  rw [expect_smul,expect_smul,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  simp only [expect_apply,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    map_inv₀,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

variable {R ε : ℝ}

private theorem small (h : Controlled M x Ω (R*t^2)) (hΩ : ‖Ω‖ = 1) (hR : 1 ≤ R)
    (ht : 0 < t) (ht' : t < 1) (he : 4*R^2*t ≤ ε) :
    Admissible M x Ω ∧ reading M x Ω ≤ ε ∧ ‖x‖ ≤ R*t := by
  have hr := zero_lt_one.trans_le hR
  have hh : R ≤ R^2 := by rw [sq]; exact le_mul_of_one_le_left hr.le hR
  have h₀ := (h.norm_sq hΩ).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg t))
  rw [← mul_pow] at h₀
  obtain ⟨ha,hb⟩ := h.limit hΩ
  refine ⟨ha,hb.trans (le_trans ?_ he),(sq_le_sq₀ (norm_nonneg _) (mul_pos hr ht).le).mp h₀⟩
  have hl : R*t^2 ≤ R^2*t :=
    mul_le_mul hh (by rw [sq]; exact mul_le_of_le_one_right ht.le ht'.le)
      (sq_nonneg _) (sq_nonneg _)
  linarith only [hl,show 0 ≤ R^2*t by positivity]

theorem Ready.compare (h : Ready M x Ω) (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hε : 0 < ε) :
    ∃ Y ∈ M.commutant, ∃ w v : H, Together M x w (Y Ω) v ∧ Admissible M w Ω ∧
      Admissible M v Ω ∧ reading M w Ω ≤ ε ∧ reading M v Ω ≤ ε ∧
      4*‖x‖*‖w‖ ≤ ε ∧ 4*‖Y Ω‖*‖v‖ ≤ ε := by
  obtain ⟨_,B,hB,h⟩ := h
  let R := 6*(B+1)+‖x‖
  have h₁ : 6*(B+1) ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hR : 1 ≤ R := by linarith only [h₁,hB]
  have hr := zero_lt_one.trans_le hR
  obtain ⟨t,ht,hs⟩ := exists_between (lt_min one_pos (div_pos hε (by positivity : 0 < 4*R^2)))
  obtain ⟨ht',he⟩ := lt_min_iff.mp hs
  have he' := ((lt_div_iff₀' (by positivity : 0 < 4*R^2)).mp he).le
  obtain ⟨Y,hY,hb,hz⟩ := h (t^4) (by positivity)
  let a := Real.sqrt (1+t^2)
  let b := Real.sqrt (1+(t⁻¹)^2)
  let z := x - Y Ω
  let w := (t:ℂ) • Y Ω - ((t⁻¹:ℝ):ℂ) • z
  let v := (b:ℂ) • z
  let U := (a:ℂ) • Y
  have hU : U ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hY _
  have hw : Controlled M w Ω (R*t^2) := by
    refine (((controlled hY hb).smul ht).sub (hz.smul (inv_pos.mpr ht)) hm hΩ).weaken ?_
    have hh : (t⁻¹)^2 * t^4 = t^2 := by field_simp
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  have hv : Controlled M v Ω (R*t^2) := by
    refine (hz.smul (Real.sqrt_pos.mpr (by positivity : 0 < 1+(t⁻¹)^2))).weaken ?_
    rw [Real.sq_sqrt (by positivity),add_mul,one_mul,
      show (t⁻¹)^2 * t^4 = t^2 by field_simp]
    have ht₂ : t^2 ≤ 1 := pow_le_one₀ ht.le ht'.le
    have h₂ : 2 ≤ R := by linarith only [h₁,hB]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht₂ (sq_nonneg t)]
  obtain ⟨h₃,h₄,h₅⟩ := small hw hΩ hR ht ht' he'
  obtain ⟨h₆,h₇,h₈⟩ := small hv hΩ hR ht ht' he'
  have hu : ‖U Ω‖ ≤ R := by
    have hh : ‖Y Ω‖^2 ≤ B := (le_add_of_nonneg_left (reading_nonneg M (Y Ω) hΩ)).trans hb
    refine (sq_le_sq₀ (norm_nonneg _) hr.le).mp ?_
    rw [show U Ω = (Real.sqrt (1+t^2):ℂ) • Y Ω from rfl,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
    have h₂ : 1+t^2 ≤ 2 := by linarith only [pow_le_one₀ ht.le ht'.le (n := 2)]
    refine (mul_le_mul h₂ hh (sq_nonneg _) zero_le_two).trans ?_
    linarith only [h₁,hB,sq_nonneg (R-1)]
  have hfee {r s : ℝ} (hl : r ≤ R) (hk : s ≤ R*t) (hn : 0 ≤ s) : 4*r*s ≤ ε :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4)) hk hn
      (by positivity)).trans ((le_of_eq (by ring : 4*R*(R*t) = 4*R^2*t)).trans he')
  refine ⟨U,hU,w,v,?_,h₃,h₆,h₄,h₇,
    hfee (le_add_of_nonneg_left (by positivity : 0 ≤ 6*(B+1))) h₅ (norm_nonneg _),
    hfee hu h₈ (norm_nonneg _)⟩
  have hd := decompose M (Y Ω) z ht
  rw [show Y Ω + z = x by unfold z; rw [add_sub_cancel]] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Approx
