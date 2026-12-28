module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Scaled

/-! A doublet paired with a second doublet at width s is a finite
exterior-word experiment at width hs, up to a fixed dilation. This
turns the weak centered estimate at h² into a strong estimate at h. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Insertion.Radial (inner_state pairing_right spin dilate_spin)

variable {p q x y : Point 2} {s t : ℝ}

theorem joint_places (ha : Good (places p q h)) (hb : Good (places x y s)) :
    Function.Injective (Fin.append (places p q h) (inversion ∘ places x y s)) := by
  let b := hb.word ![0,0]
  exact Fin.append_injective_iff.mpr ⟨ha.1, b.outer_distinct,
    fun i j e => ((ha.2.2 i).trans (b.outside j)).ne (congrArg radius e)⟩

theorem scaled_one (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (ha : Good (places p q h)) (hb : Good (places x y s)) (i j : Fin 2) :
    ⟪h ^ (2 * Δ) • state (magneticExtension K) Δ ![i,i] (places p q h),
      s ^ (2 * Δ) • state (magneticExtension K) Δ ![j,j] (places x y s)⟫ =
    partnerFactor Δ t x y * ((t * (h * s)) ^ (2 * Δ) *
      K (2 + 2) (Fin.append ![i,i] ![j,j])
        (Fin.append (places p q (t * (h * s))) (partner x y t))) := by
  have hd := dilate_spin hc (Fin.append ![i,i] ![j,j]) (joint_places ha hb) 0 (mul_pos ht hs)
  rw [scaled_append hx hy hs, spin, magneticExtension_spin] at hd
  rw [real_inner_smul_left, real_inner_smul_right, inner_state hc _ ha _ hb, pairing_right hc,
    place_scale Δ j hs hb]
  erw [hd, spin, magneticExtension_spin]
  have hfactor := partner_factor hx hy hh hs ht Δ
  conv_lhs => rw [← mul_assoc (s ^ (2 * Δ)) _ _, ← mul_assoc]
  conv_rhs => rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * K (2 + 2) (Fin.append ![i,i] ![j,j])
    (Fin.append (places p q h) (inversion ∘ places x y s))) hfactor

theorem scaled_inner (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (ha : Good (places p q h)) (hb : Good (places x y s)) :
    ⟪scaled K Δ p q h, scaled K Δ x y s⟫ =
      partnerFactor Δ t x y * ∑ j : Fin 2, doublet K Δ ![j,j] (partner x y t) p q (t * (h * s)) := by
  rw [scaled, scaled, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_inner, doublet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => scaled_one hc hx hy hh hs ht ha hb i j

theorem double_positive (ht : 0 < t) :
    Tendsto (fun h => t * (h * h)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using (hh.mul hh).const_mul t
  · filter_upwards [self_mem_nhdsWithin] with h h' using mul_pos ht (mul_pos h' h')

theorem even_inner (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    Tendsto (fun t => ⟪even K Δ p q t, scaled K Δ x y t⟫ / t ^ 6) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, ha, hb⟩ := partner_exterior hx hy
  have hd := partner_distinct hxy ha
  have he (j : Fin 2) :=
    (even_center hν hS h ![j,j] hd hb hpq).comp (double_positive ha)
  have hl := ((he 0).add (he 1)).const_mul (partnerFactor Δ a x y * a ^ 3)
  rw [add_zero, mul_zero] at hl
  have hc := magneticExtension_conformal hν hS h
  have hn := half_ne hpq
  have hd' : half p q ≠ -(half p q) := fun e => hn (neg_eq_self.mp e.symm)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_good hp hq hpq, eventually_good hx hy hxy,
    eventually_good (neg_ne_zero.mpr hq) (neg_ne_zero.mpr hp) (mt neg_inj.mp hpq.symm),
    eventually_good hn (neg_ne_zero.mpr hn) hd'] with t ht h₁ h₂ h₃ h₄
  change 0 < t at ht
  rw [even, inner_sub_left, inner_add_left, real_inner_smul_left,
    scaled_inner hc hx hy ht ht ha h₁ h₂, scaled_inner hc hx hy ht ht ha h₃ h₂,
    scaled_inner hc hx hy ht ht ha h₄ h₂]
  simp only [Fin.sum_univ_two, Function.comp_apply]
  field_simp
  ring

/-- The common displacement has no even term at order three in
the magnetic Hilbert norm, without a spectral gap assumption. -/
theorem even_strong (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) :
    Tendsto (fun t => (t ^ 3)⁻¹ • even K Δ p q t) (𝓝[>] 0) (𝓝 0) := by
  have he {a b : Point 2} := even_inner (x := a) (y := b) hν hS h hp hq hpq
  have hn := half_ne hpq
  have h₁ := he hp hq hpq
  have h₂ := he (neg_ne_zero.mpr hq) (neg_ne_zero.mpr hp) (mt neg_inj.mp hpq.symm)
  have h₃ := he hn (neg_ne_zero.mpr hn) (fun e => hn (neg_eq_self.mp e.symm))
  have hl := (h₁.add h₂).sub (h₃.const_mul 2)
  rw [add_zero, mul_zero, sub_zero] at hl
  have hs : Tendsto (fun t => ‖(t ^ 3)⁻¹ • even K Δ p q t‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine hl.congr fun t => ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, ← pow_mul,
      ← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rhs; rw [even]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have hv := hs.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hv
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
