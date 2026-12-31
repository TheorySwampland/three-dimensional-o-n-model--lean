module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Missing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Value
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two small positive defects can be prepared in the
commutant. They turn the compressed vectors into a pair of
mixtures with exactly the same state on the inside algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend

open ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star_mul)
open Read.Align (Close start start_norm contract)
open scoped ComplexOrder InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y W : H →L[ℂ] H} {t ε : ℝ}

open Corner.Mix (Together)
open Read.Mix (expect_smul)
variable {U V : H →L[ℂ] H} {r : ℝ}

theorem root (hW : W ∈ M.commutant) (hY : Y ∈ M.commutant)
    (h : Compression Ω Y ε t W) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ U ∈ M.commutant, ‖U‖ ≤ 1 ∧ star U * U = missing W Y t ∧
      ‖U Ω‖^2 = mass W Y t Ω := by
  let D := missing W Y t
  let u := CFC.sqrt D
  have h₁ : star u * u = D := by
    rw [show u = CFC.sqrt D from rfl,(CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self _ h.nonneg
  refine ⟨u,VonNeumannAlgebra.mem_commutant_iff.mpr (fun a ha => ?_),?_,h₁,?_⟩
  · have hc : Commute a D := VonNeumannAlgebra.mem_commutant_iff.mp (missing_mem hW hY t) _ ha
    exact (hc.symm.cfcₙ_nnreal NNReal.sqrt).symm.eq
  · have hn : ‖D‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg D h.nonneg).mpr (h.upper ht hu)
    rw [← h₁,CStarRing.norm_star_mul_self] at hn
    nlinarith only [hn]
  have he := square u Ω
  rw [h₁] at he
  exact Complex.ofReal_injective (he.symm.trans (h.mass Ω))

theorem acted (hY : Y ∈ M.commutant) {a : H →L[ℂ] H} (ha : a ∈ M) (Ω : H) :
    expect (Y Ω) a = expect Ω (star Y * Y * a) := by
  rw [mul_assoc,← VonNeumannAlgebra.mem_commutant_iff.mp hY _ ha,expect_star_mul,
    mul_apply_eq_comp,expect_apply]

theorem equal (hW : W ∈ M.commutant) (hY : Y ∈ M.commutant)
    (hU : U ∈ M.commutant) (hV : V ∈ M.commutant)
    (hu : star U * U = missing W Y (r^2)) (hv : star V * V = missing W 1 (r^2)) (Ω : H) :
    Together M ((r:ℂ) • (Y*W) Ω) (U Ω) ((r:ℂ) • W Ω) (V Ω) := by
  intro a ha
  rw [expect_smul,expect_smul,acted (mul_mem hY hW) ha,acted hU ha,
    acted hW ha,acted hV ha,hu,hv]
  simp only [missing,one_mul,sub_self,smul_zero,add_zero,add_mul,sub_mul,smul_mul_assoc,
    map_add,map_sub,map_smul,smul_eq_mul,Complex.ofReal_pow]
  ring

omit [CompleteSpace H] in
theorem weak (h : Compression Ω Y ε (r^2) W) (hΩ : ‖Ω‖ = 1) (hy : ‖Y Ω‖ = 1)
    (he : ε ≤ 1) (hr : 0 < r) (hk : ‖Y‖ * r ≤ ε) :
    ‖Ω - W Ω‖ ≤ r ∧ ‖Y Ω - (Y*W) Ω‖ ≤ ‖Y‖ * r ∧
    mass W Y (r^2) Ω ≤ r^2 * (3*ε) ∧ mass W 1 (r^2) Ω ≤ r^2*ε := by
  obtain ⟨hd,hb⟩ := h.errors hΩ
  have hl : ‖Ω - W Ω‖ ≤ r := by
    have hu := hd.trans (mul_le_of_le_one_right (sq_nonneg _) he)
    exact le_of_sq_le_sq hu hr.le
  have hn : ‖Y Ω - (Y*W) Ω‖ ≤ ‖Y‖ * r := by
    rw [mul_apply_eq_comp,← map_sub]
    exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  refine ⟨hl,hn,?_,?_⟩
  · have hi : 1 - ‖Y (W Ω)‖ ≤ ε := by
      have hh := norm_sub_norm_le (Y Ω) ((Y*W) Ω)
      rw [hy] at hh
      exact hh.trans (hn.trans hk)
    have hv : ‖W Ω‖ ≤ 1 := (W.le_of_opNorm_le h.bound Ω).trans_eq (by rw [one_mul,hΩ])
    have hd : ‖W Ω‖^2 - ‖Y (W Ω)‖^2 ≤ 2*ε := by
      linarith only [hi,pow_le_one₀ (norm_nonneg _) hv (n := 2),sq_nonneg (1-‖Y (W Ω)‖)]
    unfold mass
    linarith only [hb,mul_le_mul_of_nonneg_left hd (sq_nonneg r)]
  rw [mass,one_apply_eq_self,sub_self,mul_zero,add_zero]
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
