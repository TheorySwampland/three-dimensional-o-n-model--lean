module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Window
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Curvature

/-! A uniform second moment estimate from the curvature of a one-site column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open MeasureTheory Stiffness
open Stiffness.Slab (fieldStiffness)
open Stiffness.Deficit (fieldPhase fieldContact columnCurrent)
open FixedCenter.Large.Spectrum (continuous_contact contact_le_one)

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem fieldStiffness_le (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h) :
    fieldStiffness β i j h ≤ β := by
  have hc : fieldContact β i j h ≤ 1 := by
    have hcont := continuous_contact i j (0 : Site) (Pi.single 0 1)
    unfold fieldContact
    refine (integral_mono (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))
      (integrable_const 1)
      (fun _ => contact_le_one hij _ _)).trans_eq ?_
    simp
  have hb := mul_le_of_le_one_right hβ.le hc
  by_contra! ha
  obtain ⟨n,hn⟩ := exists_nat_gt (256 * Twist.IsPositive.decayConst * β /
    (fieldStiffness β i j h - β))
  have hd := (div_lt_iff₀ (sub_pos.mpr ha)).mp
    (hn.trans (lt_add_of_pos_right _ one_pos))
  have he := Deficit.column_curvature_ge (L := 0) hN hβ hh hij (Nat.succ_pos n)
  have hp : 0 ≤ ∫ σ, columnCurrent β i j 0 n.succ σ ^ 2 ∂(fieldPhase β i h).toMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  simp only [Nat.cast_zero,Nat.cast_succ,mul_zero,zero_add,one_pow,mul_one] at he
  linarith only [he,hd,hp,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n : ℝ) + 1)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
