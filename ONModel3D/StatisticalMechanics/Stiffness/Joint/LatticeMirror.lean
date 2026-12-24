module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeFamily
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeStep
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ReflectedMoment
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! A lattice reflection of the configuration reflects the joint test exactly at
every scale. It maps bonds to bonds and midpoints to midpoints, and a current changes
its sign when the bond changes its orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem sample_mirror (w : Normal) (r : Scale) (x : Site) :
    samplePoint r (w.mirror.site x) = w.mirror.reflect (samplePoint r x) := by
  rw [samplePoint_eq_latticePoint, samplePoint_eq_latticePoint, w.mirror.reflect_grid]

theorem currentField_single (r : Scale) (i : Fin 3) (f : RealTest) (σ : SpinConfiguration N) :
    currentField β T r (Pi.single i f) σ =
      r.val ^ (-(3:ℝ)/2) * ∑' x : Site, f (bondPoint r i x) * current β T i x σ := by
  refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) ?_
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · rw [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hj]

theorem currentField_mirror_single (hT : T.adjoint = -T) (w : Normal) (r : Scale) (i : Fin 3)
    (f : RealTest) (σ : SpinConfiguration N) :
    currentField β T r (Pi.single i f) (σ ∘ w.mirror.site) =
      ∑ k, w.mirror.reflect (Pi.single i 1) k *
        currentField β T r (Pi.single k (compFlip w f)) σ := by
  obtain ⟨k,s,hs,h1,h2⟩ := exists_step w i
  rw [h2, Finset.sum_eq_single k (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp),
    Pi.single_eq_same, currentField_single, currentField_single, mul_left_comm (s:ℝ), ← tsum_mul_left (a := (s:ℝ))]
  refine congrArg (r.val ^ (-(3:ℝ)/2) * ·) ?_
  have hr : (0:ℝ) < r.val := r.property
  have hb (x : Site) : w.mirror.reflect (bondPoint r i x) =
      samplePoint r (w.mirror.site x) + (2 * r.val)⁻¹ • (Pi.single k (s:ℝ) : Point 2) := by
    rw [bondPoint, map_add, map_smul, h2, sample_mirror]
  have hc (x : Site) : current β T i x (σ ∘ w.mirror.site) =
      β * ⟪T (σ (w.mirror.site x)).val, (σ (w.mirror.site x + Pi.single k s)).val⟫_ℝ := by
    rw [current, Function.comp_apply, Function.comp_apply, h1]
  rcases hs with rfl | rfl
  · rw [← w.mirror.site.tsum_eq fun x => ((1:ℤ):ℝ) * (compFlip w f (bondPoint r k x) *
      current β T k x σ)]
    refine tsum_congr fun x => ?_
    have h3 : bondPoint r k (w.mirror.site x) = w.mirror.reflect (bondPoint r i x) := by
      rw [hb, Int.cast_one, bondPoint]
    rw [hc, compFlip_apply, h3, w.mirror.reflect_involutive, Int.cast_one, one_mul]
    rfl
  · rw [← (w.mirror.site.trans (Equiv.subRight (Pi.single k 1 : Site))).tsum_eq fun x =>
      ((-1:ℤ):ℝ) * (compFlip w f (bondPoint r k x) * current β T k x σ)]
    refine tsum_congr fun x => ?_
    have h3 : bondPoint r k (w.mirror.site x - Pi.single k 1) =
        w.mirror.reflect (bondPoint r i x) := by
      rw [hb]
      funext j
      by_cases h : j = k
      · subst h
        simp only [bondPoint, samplePoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul]
        push_cast
        field_simp
        ring
      · simp [bondPoint, samplePoint, Pi.single_eq_of_ne h]
    simp only [Equiv.trans_apply, Equiv.subRight_apply]
    rw [hc, compFlip_apply, h3, w.mirror.reflect_involutive, current, sub_add_cancel,
      Ward.skew_inner hT (σ (w.mirror.site x)).val, Pi.single_neg, ← sub_eq_add_neg,
      real_inner_comm]
    push_cast
    ring

/-- The joint field of the reflected configuration is the field of the reflected test. -/
theorem jointField_mirror (hT : T.adjoint = -T) (v y : SpinSpace N) (w : Normal) (r : Scale)
    (u : Test) (σ : SpinConfiguration N) :
    jointField β T v y r u (σ ∘ w.mirror.site) = jointField β T v y r (flip w u) σ := by
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← currentLinear_apply, ← currentLinear_apply,
      ← Finset.univ_sum_single (fun i => u (some i)),
      ← Finset.univ_sum_single (fun i => flip w u (some i)), map_sum, map_sum]
    simp only [currentLinear_apply, currentField_mirror_single hT]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← currentLinear_apply, ← smul_eq_mul, ← map_smul, ← map_sum, ← Pi.single_smul']
    refine congrArg _ ?_
    funext j
    by_cases h : j = k
    · subst h
      simp only [Finset.sum_apply, Pi.single_eq_same]
      rfl
    · simp [Finset.sum_apply, Pi.single_eq_of_ne h]
  · refine fluctuation_reflect v r w.mirror.reflect_involutive (sample_mirror w r) _ _
      (fun z => ?_) σ
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
