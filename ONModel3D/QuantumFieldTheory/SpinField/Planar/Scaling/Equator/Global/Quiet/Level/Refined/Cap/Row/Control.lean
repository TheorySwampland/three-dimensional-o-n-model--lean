module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Paired
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real contractions suffice for the norm of the mixed
functional, by rephasing and taking the self-adjoint part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply expect_star)
open Read.Align (phase)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Y A : H →L[ℂ] H} {b : ℝ}

def Control (M : VonNeumannAlgebra H) (Ω : H) (Y : H →L[ℂ] H) (b : ℝ) : Prop :=
  ∀ A ∈ M, ‖A‖ ≤ 1 → ‖expect Ω (Y*A)‖ ≤ b

omit [CompleteSpace H] in
theorem reading (hΩ : ‖Ω‖ = 1) (hn : ‖A‖ ≤ 1) : ‖expect Ω A‖ ≤ 1 := by
  rw [expect_apply]
  exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hΩ.le).trans
    ((A.le_of_opNorm_le hn Ω).trans_eq (by rw [hΩ,one_mul])))

theorem control (hΩ : ‖Ω‖ = 1) (hn : ‖Y‖ ≤ 1) : Control M Ω Y 1 := by
  intro A _ ha
  exact reading hΩ ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hn))

theorem self_control (hy : Y ∈ M.commutant) (hs : star Y = Y)
    (h : ∀ B ∈ M, star B = B → ‖B‖ ≤ 1 → (expect Ω (Y*B)).re ≤ b) :
    Control M Ω Y b := by
  intro A ha hn
  obtain ⟨c,hc,he⟩ := Read.Align.phase (expect Ω (Y*A))
  let B := c • A
  have hb : B ∈ M := M.toStarSubalgebra.smul_mem ha _
  have h₁ : ‖B‖ ≤ 1 := by unfold B; rw [norm_smul,hc,one_mul]; exact hn
  have h₂ : ‖Read.Align.part B‖ ≤ 1 := by
    rw [Read.Align.part,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num)]
    have hh := norm_add_le B (star B)
    rw [norm_star] at hh
    linarith only [hh,h₁]
  have hm := h (Read.Align.part B) (M.toStarSubalgebra.smul_mem (add_mem hb (star_mem hb)) _)
    (Read.Align.part_self B).star_eq h₂
  have hh : expect Ω (Y*star B) = star (expect Ω (Y*B)) := by
    rw [← expect_star,star_mul,hs,VonNeumannAlgebra.mem_commutant_iff.mp hy _ (star_mem hb)]
  rw [Read.Align.part,mul_smul_comm,mul_add,map_smul,map_add,hh,smul_eq_mul,
    Complex.re_ofReal_mul,Complex.add_re,Complex.star_def,Complex.conj_re] at hm
  have hz : expect Ω (Y*B) = (‖expect Ω (Y*A)‖:ℂ) := by
    unfold B
    rw [mul_smul_comm,map_smul,smul_eq_mul,he]
  rw [hz,Complex.ofReal_re] at hm
  linarith only [hm]

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

theorem test_control (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (Y : self M.commutant)
    (hb : ∀ Z : self M.commutant, ‖Z‖ ≤ 1 →
      ⟪quarter h' (by rwa [VonNeumannAlgebra.commutant_commutant]) Z,
        quarter h' (by rwa [VonNeumannAlgebra.commutant_commutant]) Y⟫_ℝ ≤ b) :
    Control M Ω Y.val b := by
  have hd : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  refine self_control Y.property.1 Y.property.2 fun B hB hs hn => ?_
  exact real_part h' hd Y hb (by rwa [VonNeumannAlgebra.commutant_commutant]) hs hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
