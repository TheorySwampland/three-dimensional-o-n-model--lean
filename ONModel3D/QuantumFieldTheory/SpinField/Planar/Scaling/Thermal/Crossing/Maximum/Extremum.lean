module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Visible
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Trace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint

/-! At a maximum of the unit-axis reading over a fixed exponent,
the variance discrepancy is nonnegative at every dilation. Testing
the contact trace on the inversely dilated probe forces equality.
This obtains a fixed law of that exponent even when other limits
are invisible on the separated chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Rigid (line continuousOn_line)
open Equator.Orbit (gain gain_pos act act_mem)
open Equator.Magnetic (kernel kernel_act continuousOn_kernel)
open Selection.Observation (variance discrepancy)
open Scaling.Dilation (probe)

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ : ℝ}

theorem move (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (s : Spacing) :
    Homogeneous (act f s Q) Δ := by
  intro n l x hx r
  let y := s.val⁻¹ • x
  have hi : Function.Injective y := fun _ _ he =>
    hx (smul_right_injective _ (inv_ne_zero s.property.ne') he)
  have hj : Function.Injective (r.val • y) := fun _ _ he =>
    hi (smul_right_injective _ r.property.ne' he)
  have he : s.val • y = x := smul_inv_smul₀ s.property.ne' x
  have ht : s.val • (r.val • y) = r.val • x := by rw [smul_comm s.val,he]
  have ha : kernel Q n l y = gain f s Q ^ n * kernel (act f s Q) n l (s.val • y) :=
    kernel_act hν hS hf hQ s l hi
  have hb : kernel Q n l (r.val • y) =
      gain f s Q ^ n * kernel (act f s Q) n l (s.val • (r.val • y)) :=
    kernel_act hν hS hf hQ s l hj
  apply mul_left_cancel₀ (pow_pos (gain_pos hf (cluster_unit hν hS hf hQ).1 s) n).ne'
  rw [ht] at hb
  rw [he] at ha
  rw [← hb,h n l y hi r,ha,mul_left_comm]

theorem compact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (Δ : ℝ) :
    IsCompact {P : ↥(clusterLaws ν S f) | Homogeneous P.val Δ} := by
  have : CompactSpace ↥(clusterLaws ν S f) :=
    isCompact_iff_compactSpace.mp (Equator.clusterLaws_compact hν hS hf)
  apply IsClosed.isCompact
  simp only [Homogeneous,Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun l => isClosed_iInter fun x =>
    isClosed_iInter fun hx => isClosed_iInter fun r => ?_
  have hi : Function.Injective (r.val • x) := fun _ _ e =>
    hx (smul_right_injective _ r.property.ne' e)
  exact isClosed_eq (continuousOn_kernel hν hS hf l hi).domRestrict
    (continuous_const.mul (continuousOn_kernel hν hS hf l hx).domRestrict)

theorem scales_of_max (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hp : 0 < line Q 1)
    (hmax : ∀ r : Spacing, line (act f r Q) 1 ≤ line Q 1) :
    Scales Q Δ := by
  have hu : variance Q f = 1 := by
    simpa only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const] using!
      (cluster_unit hν hS hf hQ).2
  have hl (r : Spacing) : (r.val ^ (Δ - 3)) ^ 2 ≤ variance Q (probe r f) := by
    have hv : 0 ≤ variance Q (probe r f) := by
      simp only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const]
      exact integral_nonneg fun _ => sq_nonneg _
    have he : r.val^3 * (r.val ^ (Δ - 3))^2 = r.val ^ (2*Δ-3) := by
      rw [← Real.rpow_mul_natCast r.property.le,← Real.rpow_natCast,
        ← Real.rpow_add r.property]
      congr 1
      push_cast
      ring
    apply le_of_mul_le_mul_left _ (pow_pos r.property 3)
    apply le_of_mul_le_mul_right _ hp
    rw [he,← h.transported hν hS hf hQ]
    exact mul_le_mul_of_nonneg_left (hmax r) (mul_nonneg (pow_nonneg r.property.le _) hv)
  obtain ⟨_,_,hm,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  refine Equator.Law.scales_of_separated hν hS hf hQ ?_ (Equator.Law.read_dilation hm.1 hk h)
  intro s
  let r : Spacing := ⟨s.val⁻¹,inv_pos.mpr s.property⟩
  have he : probe r (probe s f) = f := by
    apply SchwartzMap.ext
    intro x
    change f (s.val • s.val⁻¹ • x) = f x
    rw [smul_inv_smul₀ s.property.ne']
  have hd : 0 ≤ discrepancy Q Δ f r := by
    rw [discrepancy,hu,mul_one]
    exact sub_nonneg.mpr (hl r)
  rw [← h.scaled_trace hν hS hf hQ r s] at hd
  have hh := nonneg_of_mul_nonneg_right hd (pow_pos s.property 3)
  rw [discrepancy,he,hu,sub_nonneg] at hh
  have ht : variance Q (probe s f) = (s.val ^ (Δ - 3)) ^ 2 := by
    apply le_antisymm _ (hl s)
    apply le_of_mul_le_mul_left _ (pow_pos (Real.rpow_pos_of_pos r.property (Δ-3)) 2)
    refine hh.trans_eq ?_
    simp only [r, Real.inv_rpow s.property.le, inv_pow,inv_mul_cancel₀
      (pow_pos (Real.rpow_pos_of_pos s.property (Δ-3)) 2).ne']
  simpa only [variance,FirstZero.Ball.RealWord,mixedMoment,Fin.prod_const] using! ht

theorem fixed_at_max (h : Homogeneous Q Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hp : 0 < line Q 1) :
    ∃ P ∈ clusterLaws ν S f, line Q 1 ≤ line P 1 ∧ Scales P Δ := by
  have hc : Continuous (fun P : ↥(clusterLaws ν S f) => line P.val 1) :=
    (continuousOn_line hν hS hf one_pos).domRestrict
  obtain ⟨P,hP,hmax⟩ := (compact hν hS hf Δ).exists_isMaxOn ⟨⟨Q,hQ⟩,h⟩ hc.continuousOn
  have he : line Q 1 ≤ line P.val 1 := hmax (show Homogeneous (⟨Q,hQ⟩ :
    ↥(clusterLaws ν S f)).val Δ from h)
  change Homogeneous P.val Δ at hP
  refine ⟨P.val,P.property,he,hP.scales_of_max hν hS hf P.property (hp.trans_le he) ?_⟩
  intro s
  exact hmax (show Homogeneous (⟨_,act_mem hν hS hf P.property s⟩ :
    ↥(clusterLaws ν S f)).val Δ from hP.move hν hS hf P.property s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous
