module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Blend.Compression
public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The compressed effects are differences of positive contractions.
Their masses on the vacuum are small, although the operators
themselves need not have small norm. -/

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

def missing (W Y : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  W - star W * W + (t:ℂ) • (star W * W - star (Y*W) * (Y*W))

def mass (W Y : H →L[ℂ] H) (t : ℝ) (z : H) : ℝ :=
  (expect z W).re - ‖W z‖^2 + t*(‖W z‖^2 - ‖Y (W z)‖^2)

theorem square (Y : H →L[ℂ] H) (z : H) :
    expect z (star Y * Y) = ((‖Y z‖^2:ℝ):ℂ) := by
  rw [expect_star_mul,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

omit [CompleteSpace H] in
private theorem positive {Q : H →L[ℂ] H} {g : H → ℝ}
    (he : ∀ z, expect z Q = (g z:ℂ)) (hg : ∀ z, 0 ≤ g z) : 0 ≤ Q := by
  rw [nonneg_iff_isPositive,isPositive_iff_complex]
  intro z
  have hh : ⟪Q z,z⟫_ℂ = (g z:ℂ) := by
    rw [← inner_conj_symm]
    change star (expect z Q) = _
    rw [he,Complex.star_def,Complex.conj_ofReal]
  rw [hh]
  exact ⟨rfl,hg z⟩

theorem Compression.mass (h : Compression Ω Y ε t W) (z : H) :
    expect z (missing W Y t) = (Blend.mass W Y t z:ℂ) := by
  rw [missing,map_add,map_sub,map_smul,map_sub,smul_eq_mul,square,square,
    Blend.mass,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sub,h.real]
  rfl

theorem Compression.nonneg (h : Compression Ω Y ε t W) : 0 ≤ missing W Y t := by
  apply positive h.mass
  intro z
  unfold Blend.mass
  linarith only [h.second z]

omit [CompleteSpace H] in
theorem Compression.identity (h : Compression Ω Y ε t W) :
    Compression Ω (1 : H →L[ℂ] H) ε t W := by
  refine ⟨h.bound,h.real,h.first,?_,?_⟩
  · intro z
    rw [one_apply_eq_self]
    linarith only [h.first z]
  exact h.loss

theorem Compression.upper (h : Compression Ω Y ε t W) (ht : 0 ≤ t) (hu : t ≤ 1) :
    missing W Y t ≤ 1 := by
  have hw : 0 ≤ W := positive (fun z => (h.real z).symm)
    (fun z => (sq_nonneg _).trans (h.first z))
  have he : missing W Y t ≤ W := by
    rw [← sub_nonneg]
    refine positive (g := fun z => (expect z W).re - Blend.mass W Y t z) (fun z => ?_) ?_
    · rw [map_sub,h.mass,Complex.ofReal_sub,h.real]
    intro z
    unfold Blend.mass
    linarith only [mul_nonneg ht (sq_nonneg ‖Y (W z)‖),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg ‖W z‖)]
  exact he.trans ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hw).mp h.bound)

theorem missing_mem (hw : W ∈ M.commutant) (hy : Y ∈ M.commutant) (t : ℝ) :
    missing W Y t ∈ M.commutant := by
  have hm := mul_mem (star_mem hw) hw
  have hn := mul_mem hy hw
  exact add_mem (sub_mem hw hm) (M.commutant.toStarSubalgebra.smul_mem
    (sub_mem hm (mul_mem (star_mem hn) hn)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Blend
