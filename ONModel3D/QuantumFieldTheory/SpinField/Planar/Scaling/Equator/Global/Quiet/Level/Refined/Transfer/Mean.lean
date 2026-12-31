module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Moment
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Represent the equally weighted pair by one commutant square
root. Its operator norm has the same exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Corner.Mix (Together)
open scoped ComplexOrder

theorem mean (hy : Fit M Ω x k Y) (hz : Fit M Ω y k Z) :
    ∃ W ∈ M.commutant, ‖W‖ ≤ exp (3*k) ∧ ‖W Ω‖ = 1 ∧
      Together M (Y Ω) (Z Ω) (W Ω) (W Ω) := by
  let a := Real.sqrt (1/2)
  let U := (a:ℂ) • Y
  let V := (a:ℂ) • Z
  let D := star U * U + star V * V
  let W := CFC.sqrt D
  have hu : U ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hy.remote _
  have hv : V ∈ M.commutant := M.commutant.toStarSubalgebra.smul_mem hz.remote _
  have hm : D ∈ M.commutant :=
    add_mem (mul_mem (star_mem hu) hu) (mul_mem (star_mem hv) hv)
  have hw : W ∈ M.commutant := by
    refine VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb => ?_
    have hc : Commute b D := VonNeumannAlgebra.mem_commutant_iff.mp hm _ hb
    exact (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  have he : star W * W = D := by
    rw [show W = CFC.sqrt D from rfl,(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
  have ha : 0 < a := by unfold a; positivity
  have h₂ : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hn : ‖W‖^2 ≤ exp (3*k)^2 := by
    rw [sq,← CStarRing.norm_star_mul_self,he]
    refine (norm_add_le (star U * U) (star V * V)).trans ?_
    rw [CStarRing.norm_star_mul_self,CStarRing.norm_star_mul_self,← sq,← sq,
      show U = (a:ℂ) • Y from rfl,show V = (a:ℂ) • Z from rfl,
      norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_pow,mul_pow,h₂]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hy.norm 2,pow_le_pow_left₀ (norm_nonneg _) hz.norm 2]
  have hh : Together M (Y Ω) (Z Ω) (W Ω) (W Ω) := by
    intro b hb
    rw [Blend.acted hw hb,he,show D = star U*U + star V*V from rfl,add_mul,map_add,
      ← Blend.acted hu hb,← Blend.acted hv hb,
      show U Ω = (a:ℂ) • Y Ω from rfl,show V Ω = (a:ℂ) • Z Ω from rfl,
      Read.Mix.expect_smul,Read.Mix.expect_smul,← Complex.ofReal_pow,h₂]
    push_cast
    ring
  refine ⟨W,hw,le_of_sq_le_sq hn (exp_pos _).le,?_,hh⟩
  have hi := congrArg Complex.re (hh 1 (one_mem _))
  have ht (z : H) : (expect z 1).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  simp only [Complex.add_re,ht,hy.unit,hz.unit,one_pow] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hi])

omit [CompleteSpace H] in
theorem expect_dist (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖Y‖ ≤ 1) :
    ‖expect x Y - expect y Y‖ ≤ 2*‖x-y‖ := by
  have he : expect x Y - expect y Y = ⟪x-y,Y x⟫_ℂ + ⟪y,Y (x-y)⟫_ℂ := by
    rw [expect_apply,expect_apply,inner_sub_left,map_sub,inner_sub_right]
    ring
  rw [he,two_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_inner_le_norm ..).trans ?_)
    ((norm_inner_le_norm ..).trans ?_))
  · exact mul_le_of_le_one_right (norm_nonneg _) ((Y.le_of_opNorm_le hn x).trans_eq (by rw [hx,one_mul]))
  rw [hy,one_mul]
  exact (Y.le_of_opNorm_le hn _).trans_eq (one_mul _)

theorem close (h : Quarter.Even M Ω x y ε) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h₁ : Fit M Ω x k Y) (h₂ : Fit M Ω y k Z) (hw : Together M (Y Ω) (Z Ω) (W Ω) (W Ω)) :
    Read.Align.Close M Ω (W Ω) (ε+4*exp (-k)) := by
  intro b hb hn
  have ht : expect Ω b - expect (W Ω) b =
      -((2:ℂ)⁻¹ * (expect x b+expect y b) - expect Ω b) +
      (2:ℂ)⁻¹*((expect x b-expect (Y Ω) b)+(expect y b-expect (Z Ω) b)) := by
    linear_combination (1/2:ℂ) * hw b hb
  rw [ht]
  refine (norm_add_le ..).trans (add_le_add (by rw [norm_neg]; exact h b hb hn) ?_)
  rw [norm_mul,norm_inv,Complex.norm_ofNat]
  have he := (norm_add_le ..).trans (add_le_add (expect_dist hx h₁.unit hn) (expect_dist hy h₂.unit hn))
  linarith only [he,h₁.error,h₂.error]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
