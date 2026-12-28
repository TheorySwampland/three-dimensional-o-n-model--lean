module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Induction
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Truncation and the sixth-moment norm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Filter
open scoped Topology ENNReal

theorem cut_test (hX : InBox ν r X) (hi : Invariant X)
    (ho : ∀ σ, X (σ ∘ Neg.neg) = -X σ) (j : ℕ) : Test r (orbitCut X j) := by
  classical
  refine ⟨orbitCut_bounded hX.measurable j, orbitCut_dependsOn hX.dependsOn j, fun O _ => hi.orbitCut j O, ?_⟩
  · intro σ
    rw [Parity.full_point]
    have he : σ ∘ Neg.neg ∈ orbitSet X j ↔ σ ∈ orbitSet X j := by
      have h : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) =
          (Neg.neg : Site → Site) := by
        funext u i
        simp [signedPermutation,direction]
      rw [← h, orbitSet_rotate]
    simp only [orbitCut, Set.indicator_apply, he, ho]
    split <;> simp

theorem sixth_eq (hX : MemLp X 6 ν.toMeasure) :
    (eLpNorm X 6 ν.toMeasure).toReal ^ 6 = sixth ν X := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hX.aestronglyMeasurable]
  have h := Real.rpow_inv_rpow (show 0 ≤ sixth ν X from
    integral_nonneg fun _ => by positivity) (by norm_num : (6:ℝ) ≠ 0)
  norm_num [sixth,Real.norm_eq_abs] at h ⊢
  exact h

theorem cut_sixth (hX : Measurable X) (h₆ : MemLp X 6 ν.toMeasure) (j : ℕ) :
    sixth ν (orbitCut X j) ≤ (eLpNorm X 6 ν.toMeasure).toReal ^ 6 := by
  have hh : MemLp X ((6 : ℕ) : ENNReal) ν.toMeasure := by simpa using h₆
  have hi : Integrable (fun σ => |X σ| ^ 6) ν.toMeasure := by
    simpa only [Real.norm_eq_abs] using hh.integrable_norm_pow'
  rw [sixth_eq h₆]
  exact integral_mono ((bounded_pow (orbitCut_bounded hX j) 6).integrable ν) hi
    fun σ => pow_le_pow_left₀ (abs_nonneg _) (orbitCut_bound _ _ σ).1 _

theorem Control.extend {A q : ℝ} (hc : Control ν A q r s)
    (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X) (hi : Invariant X)
    (ho : ∀ σ, X (σ ∘ Neg.neg) = -X σ) (h₆ : MemLp X 6 (freeCube (2*r)).toMeasure) :
    mirror ν X s ≤ bound A q r s (eLpNorm X 6 (freeCube (2*r)).toMeasure).toReal := by
  let M := (eLpNorm X 6 (freeCube (2*r)).toMeasure).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have ht : Tendsto (fun L => bound A q r s L) (𝓝[>] M) (𝓝 (bound A q r s M)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with L hL
  have hh : M < L := hL
  apply le_of_tendsto (Shell.tendsto_mirror_cut hν hX.measurable hX.memLp s)
  exact Eventually.of_forall fun j =>
    hc _ L (cut_test hX hi ho j) (hM.trans_lt hh)
      ((cut_sixth hX.measurable h₆ j).trans (pow_le_pow_left₀ hM hh.le 6))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
