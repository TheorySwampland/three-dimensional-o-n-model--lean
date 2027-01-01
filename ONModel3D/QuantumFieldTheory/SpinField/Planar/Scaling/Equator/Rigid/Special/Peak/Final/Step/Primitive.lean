module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Joint

/-! On one time step integrate the continuous mixed response
and dilation. These primitives are jointly continuous up to the
endpoints of the curvature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open scoped Topology

namespace Step

variable {x C : ℝ} {F P Q : ℝ → ℝ → ℝ} {g k : ℝ → ℝ}

def primitive (F : ℝ → ℝ → ℝ) (t s : ℝ) := ∫ r in (0:ℝ)..t, F r s

theorem primitive_joint (hf : Joint x F) : Joint x (primitive F) := by
  let K := Icc (0:ℝ) 1 ×ˢ Peak.Exchange.band x
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let f (p : K) (u : ℝ) := F (p.val.1 * u) p.val.2
  have hc : Continuous (fun q : K × Icc (0:ℝ) 1 => f q.1 q.2) := by
    let T (q : K × Icc (0:ℝ) 1) := (q.1.val.1 * q.2.val, q.1.val.2)
    have ht : Continuous T := by unfold T; fun_prop
    refine ContinuousOn.comp_continuous hf ht fun q => ?_
    exact ⟨⟨mul_nonneg q.1.property.1.1 q.2.property.1,
      (mul_le_of_le_one_right q.1.property.1.1 q.2.property.2).trans q.1.property.1.2⟩,q.1.property.2⟩
  have hi := Continuity.integrate (μ := volume) (f := f) isCompact_Icc hc
  refine continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.fst.mul hi).congr fun p => ?_)
  change p.val.1 * (∫ u in Icc (0:ℝ) 1, f p u) = primitive F p.val.1 p.val.2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simpa only [f,primitive,smul_eq_mul,mul_zero,mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun r => F r p.val.2) p.val.1)

theorem primitive_deriv (hf : Joint x F) {s t : ℝ}
    (hs : s ∈ Peak.Exchange.band x) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun r => primitive F r s) (F t s) t := by
  have h := hf.section_time hs
  exact intervalIntegral.integral_hasDerivAt_right
    ((h.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (h.continuousAt (Icc_mem_nhds ht.1 ht.2))

def speed (F P Q : ℝ → ℝ → ℝ) (t s : ℝ) :=
  F t s + dilation (P t) (Q t) s

theorem speed_joint (hf : Joint x F) (hp : Joint x P) (hq : Joint x Q) :
    Joint x (speed F P Q) := by
  unfold Joint at *
  exact hf.add (((continuousOn_const.mul continuous_snd.continuousOn).mul hq).sub
    (continuousOn_const.mul hp))

theorem static (h : ContinuousOn g (Peak.Exchange.band x)) : Joint x (fun _ => g) :=
  h.comp continuous_snd.continuousOn fun _ hp => hp.2

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
