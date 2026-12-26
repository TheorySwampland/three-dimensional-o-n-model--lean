module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Width
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment

/-! The two positive windows of each sign are fixed before the lattice
limit. Their widths remain independent throughout the comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split Filter

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ α H : ℝ} {ρ : Fusion.Slope}

theorem four (h : Magnetic ν S z μ Δ) (hr : Gap.Complete ν ρ H) (he : Estimates ν μ ρ H)
    (ha : 0 < α) (hf : Log.Fixed (Log.excess ν) α) : FourBounds μ α := by
  intro X Y hxy f g hF hG
  obtain ⟨D,c,C,M,hD,hc,hC,hw⟩ := he X Y hxy f g hF hG
  obtain ⟨a,A,ha',hA,ht⟩ := ratios h.free ha hf hD
  have hD' := zero_lt_one.trans_le hD
  refine ⟨c*a^2,C*A^2,D/(2:ℝ)^M,by positivity,by positivity,by positivity,?_⟩
  intro u v hu hv
  obtain ⟨m,hm,hmu⟩ := choose_width hD M hu
  obtain ⟨n,hn,hnv⟩ := choose_width hD M hv
  obtain ⟨b,hb,hq⟩ := hw m n hm hn u v hmu hnv
  have hpi : (fourPoint μ (localize f X u) (localize g Y v)).im = 0 :=
    fourPoint_real h.regular (fun i => ((hF i).localize X u).window)
      (fun i => ((hG i).localize Y v).window)
  have eq (B J : ℝ) : B*J^2 * ((u.val*v.val)^α) = B * (J*u.val^α * (J*v.val^α)) := by
    rw [Real.mul_rpow u.property.le v.property.le]
    ring
  refine ⟨hpi, ge_of_tendsto hb ?_, le_of_tendsto hb ?_⟩
  · filter_upwards [hq,ht m u hmu,ht n v hnv] with j hj h₁ h₂
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h₁.1 h₂.1
      (mul_pos ha' (Real.rpow_pos_of_pos v.property _)).le
      (div_pos (rate_pos h.free _) (rate_pos h.free _)).le) hc.le).trans (hj.2 (hr _) (hr _))
  · filter_upwards [hq,ht m u hmu,ht n v hnv] with j hj h₁ h₂
    rw [eq]
    exact hj.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁.2 h₂.2
      (div_pos (rate_pos h.free _) (rate_pos h.free _)).le
      (mul_pos hA (Real.rpow_pos_of_pos u.property _)).le) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
