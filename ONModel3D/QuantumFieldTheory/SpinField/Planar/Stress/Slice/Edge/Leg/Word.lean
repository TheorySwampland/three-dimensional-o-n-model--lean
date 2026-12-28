module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Weight

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-!
# Magnetic word estimates retaining the direct edge

The continuum estimate uses the exact magnetic power. The original
site estimate only needs a strictly larger power in the two-point bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Topology

namespace Slice.Leg
open Pairing
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}

def density (p : ℝ) (v : Point 2) {n : ℕ} (Y : Config 2 (n+1)) : ℝ :=
  TwoPointRow.product p v Y + (1 + ‖v + v‖ ^ (-p)) * tailWeight p (Fin.tail Y)

theorem kernel_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    {n : ℕ} (v : Point 2) (hv : v ≠ 0) (l : Fin (n+2) → Fin 2) :
    ∀ᵐ Y : Config 2 (n+1),
      |K (n+2) l (Insertion.pairConfig v (Y 0, Fin.tail Y))| ≤
        count (n+2) 1 * density (2*Δ) v Y := by
  filter_upwards [ae_splitSites hv n] with Y hY
  let X := Insertion.pairConfig v (Y 0, Fin.tail Y)
  let C := sameColor l (fun i j => Collision.powerKernel Δ (X i) (X j))
  have hc (i j) : 0 ≤ C i j := by
    unfold C sameColor
    split
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    · exact le_rfl
  have hb (i j) (hij : i < j) :
      1 * 1 * C i j ≤ 1 * (1 + ‖X i - X j‖ ^ (-(2*Δ))) := by
    simp only [C, sameColor, one_mul, Collision.powerKernel]
    split
    · rw [neg_mul]
      have hne : X i ≠ X j := hY.ne hij.ne
      exact (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hne)
        (Collision.norm_le_radius _) (by linarith [h.lower] : -(2*Δ) ≤ 0)).trans
          (le_add_of_nonneg_left zero_le_one)
    · positivity
  obtain ⟨hn, he⟩ := Insertion.Wick.kernel hν hS h l X hY
  rw [abs_of_nonneg hn]
  refine he.trans ?_
  simpa only [one_pow, one_mul] using!
    pairSum_bound v (Y 0) (Fin.tail Y) zero_le_one zero_le_one hc hb

theorem lattice_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in (atBot : Filter Spacing), ∀ R : ℕ+,
      ∀ (l : Fin n → Fin 2) (j : Fin 3) (s : Bool) (i : Fin 2),
        ∀ᵐ Y : Config 2 (n+1),
          |magneticPair ν z t R l j s i (indices (ratioMesh t R) Y)| ≤
            C * density p ((Real.sqrt 2 * t.val) • faceDirection j s) Y := by
  obtain ⟨H,hH,h0⟩ := magnetic_dominated hν hS h hp
  refine ⟨count (n+2) H, count_pos _ hH.le, ?_⟩
  filter_upwards [eventually_forall_le_atBot.mpr h0] with t ht R l j s i
  let b := ratioMesh t R
  have hr : b ≤ t :=
    mul_le_of_le_one_right t.property.le (inv_le_one_of_one_le₀ (by exact_mod_cast R.pos))
  let v := (Real.sqrt 2 * t.val) • faceDirection j s
  have hv : v ≠ 0 := smul_ne_zero (mul_ne_zero (by positivity) t.property.ne')
    (faceDirection_ne_zero j s)
  filter_upwards [ae_splitSites hv n] with Y hY
  let X := Insertion.pairConfig v (Y 0, Fin.tail Y)
  let x := translationSite b.val ∘ X
  let L : Fin (n+2) → Fin 2 := Fin.cons i (Fin.cons i l)
  let C := sameColor L (fun k r => twoPoint ν (x r - x k) / 2)
  have hc (k r) : 0 ≤ C k r := by
    unfold C sameColor
    split
    · exact div_nonneg (Threshold.twoPoint_nonneg hν _) zero_le_two
    · exact le_rfl
  have hb (k r) (hkr : k < r) :
      (z b).val * (z b).val * C k r ≤ H * (1 + ‖X k - X r‖ ^ (-p)) := by
    unfold C sameColor
    split
    · have hg := (le_abs_self _).trans (ht b hr (X r) (X k) (hY.ne hkr.ne.symm))
      rw [norm_sub_rev] at hg
      rw [← sq, ← mul_div_assoc]
      exact (div_le_self (mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg hν _))
        (by norm_num : (1:ℝ) ≤ 2)).trans hg
    · rw [mul_zero]
      positivity
  obtain ⟨hn, he⟩ := spinMoment_bound hν L x
  rw [magneticPair, indices, splitSites_translate]
  change |(z b).val ^ (n+2) * spinMoment ν L x| ≤ _
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (z b).property.le _) hn)]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg (z b).property.le _)).trans
    (pairSum_bound v (Y 0) (Fin.tail Y) (z b).property.le hH.le hc hb)

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
