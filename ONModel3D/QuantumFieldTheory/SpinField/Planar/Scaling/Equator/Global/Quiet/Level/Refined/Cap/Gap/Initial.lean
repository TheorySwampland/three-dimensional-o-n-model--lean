module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Pair

/-! A bounded preparation on the opposite side supplies its own
initial vector. Its norm is controlled before any shrinking. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open UniqueCFT.Modular Quarter ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {A Y : H →L[ℂ] H}

def start (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (Y : H →L[ℂ] H) :=
  test h' (by rwa [VonNeumannAlgebra.commutant_commutant]) (star Y * Y) (π/2)

theorem pairing (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hY : Y ∈ M.commutant) :
    Pairs h h' (Y Ω) (start h h' Y) 1 := by
  intro A ha
  have hg : star Y * Y ∈ M.commutant := mul_mem (star_mem hY) hY
  rw [Complex.ofReal_one,one_mul,Blend.acted hY ha,
    ← VonNeumannAlgebra.mem_commutant_iff.mp hg _ ha,expect_apply,mul_apply_eq_comp,
    ← adjoint_inner_left,← star_eq_adjoint,start,opposite h h' _ ha hg]
  simp

theorem start_le (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hY : Y ∈ M.commutant)
    (hx : ‖Y Ω‖ = 1) : ‖start h h' Y‖ ≤ ‖Y‖ := by
  have hg : star Y * Y ∈ M.commutant := mul_mem (star_mem hY) hY
  have ha := test_norm h' (by rwa [VonNeumannAlgebra.commutant_commutant]) hg
  rw [star_mul,star_star,← sq] at ha
  refine (le_of_sq_le_sq ha (norm_nonneg _)).trans ?_
  rw [mul_apply_eq_comp]
  exact ((star Y).le_opNorm _).trans_eq (by rw [norm_star,hx,mul_one])

def average (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (U : Motion H)
    (Y : H →L[ℂ] H) :=
  (2:ℂ)⁻¹ • (start h h' Y + start h h' (U.conjStarAlgEquiv Y)) - Ω

theorem averaged (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hY : Y ∈ M.commutant)
    (hx : ‖Y Ω‖ = 1) (hΩ : ‖Ω‖ = 1) (U : Motion H) (hv : U Ω = Ω) (hm : conjugate U M = M) :
    ‖average h h' U Y‖ ≤ ‖Y‖ + 1 ∧ ∀ A ∈ M,
      (2:ℂ)⁻¹ * (expect (Y Ω) A + expect (U (Y Ω)) A) - expect Ω A =
        ⟪test h h' A (π/2),average h h' U Y⟫_ℂ := by
  have he : U.conjStarAlgEquiv Y ∈ M.commutant := by
    have hh : U.conjStarAlgEquiv Y ∈ conjugate U M.commutant :=
      mem_conjugate.mpr (by rw [U.conjStarAlgEquiv.symm_apply_apply]; exact hY)
    rwa [← conjugate_commutant,hm] at hh
  have hy : U.conjStarAlgEquiv Y Ω = U (Y Ω) := by
    change U (Y (U.symm Ω)) = _
    rw [show U.symm Ω = Ω from U.symm_apply_eq.mpr hv.symm]
  constructor
  · have hc : ‖U.conjStarAlgEquiv Y‖ ≤ ‖Y‖ := by
      refine opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      change ‖U (Y (U.symm z))‖ ≤ _
      rw [U.norm_map]
      simpa using Y.le_opNorm (U.symm z)
    refine (norm_sub_le ..).trans (add_le_add ?_ hΩ.le)
    rw [norm_smul,norm_inv,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (start_le h h' hY hx)
      ((start_le h h' he (by rw [hy,U.norm_map,hx])).trans hc))) (by norm_num)).trans_eq
        (by rw [← two_mul,inv_mul_cancel_left₀ two_ne_zero])
  intro A ha
  rw [← hy,average,inner_sub_right,inner_smul_right,inner_add_right,← pairing h h' hY A ha,
    ← pairing h h' he A ha,← vacuum_pair h h' ha,Complex.ofReal_one,one_mul,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
