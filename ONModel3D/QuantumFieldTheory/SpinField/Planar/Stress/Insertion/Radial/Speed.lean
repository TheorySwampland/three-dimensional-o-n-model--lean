module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Comparison

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! A subunit energy band has angular speed at most one. This bound
uses only the radial comparison and the exact translation Gram identity. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

theorem compression_upper (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (hx : x ∈ Band G Δ p) :
    ‖raised G Δ ht.radius i x‖^2 - ‖lowered G Δ ht.radius i x‖^2 ≤
      (2*p) * ‖flow G Δ t x‖^2 := by
  have hd : HasDerivAt (fun w => Real.exp ((2*p)*w)) (2*p) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*p)).exp)
  refine ge_of_tendsto (((hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).mul_const
    (‖flow G Δ t x‖^2)) ?_
  have he : Tendsto (fun w => Real.exp w * t) (𝓝[>] 0) (𝓝 t) := by
    simpa only [Real.exp_zero,one_mul] using
      ((Real.continuous_exp.tendsto 0).mul_const t).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, he.eventually_le_const ht.lt_one] with w hw hw'
  have hw₀ : 0 < w := hw
  have hs : UnitRadius (Real.exp w*t) := ⟨mul_pos (Real.exp_pos _) ht.radius.1,hw'⟩
  rw [slope_def_field,mul_zero,Real.exp_zero,sub_zero,div_mul_eq_mul_div,le_div_iff₀ hw₀]

  linarith only [compression_chord hc hb hu ht i hw₀ hs x,band_compare hc hb hx hw₀ hs]

theorem low_raised (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3)
    (hx : x ∈ Band G Δ p) (hp : p < 1) :
    ‖raised G Δ ht.radius i x‖^2 ≤ 2 * ‖flow G Δ t x‖^2 := by
  have he := compression_upper hc hb hu ht i hx
  rw [(low_primary hc hb hu hx hp).descend hc hb hu ht,norm_zero] at he
  linarith only [he,mul_le_mul_of_nonneg_right hp.le (sq_nonneg ‖flow G Δ t x‖)]

theorem velocity_flow (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : UnitRadius t) (h : i ≠ j) (hx : x ∈ Band G Δ p) :
    angularVelocity G Δ i j (flow G Δ t x) = flow G Δ t (angularVelocity G Δ i j x) := by
  have hd := (flow G Δ t).hasFDerivAt.comp_hasDerivAt 0 (velocity_deriv hc hb hu h hx)
  exact (velocity_deriv hc hb hu h (band_invariant hc hb ht p _ hx)).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun θ => turn_flow hc hb ht h θ x))

theorem velocity_compressed (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (h : i ≠ j) (hx : x ∈ Band G Δ p) :
    ⟪angularVelocity G Δ i j (flow G Δ t x), flow G Δ t y⟫_ℝ =
      ⟪interior G Δ ht.radius i j x,y⟫_ℝ := by

  rw [← flow_symm hc hb ht.radius,← velocity_flow hc hb hu ht.radius h
    (band_invariant hc hb ht.radius p _ hx), flow_mul hc hb ht.radius ht.radius,
    angularVelocity, ((interior_tangent hc hb hu ht h x).derivative hc h).deriv]

theorem low_speed (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (h : i ≠ j) (hx : x ∈ Band G Δ p) (hy : y ∈ Band G Δ p)
    (hp : p < 1) :
    2 * |⟪angularVelocity G Δ i j x,y⟫_ℝ| ≤ ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨a,ha,rfl,_⟩ := band_restore hc hb hx hr.radius
  obtain ⟨b,hb',rfl,_⟩ := band_restore hc hb hy hr.radius
  rw [velocity_compressed hc hb hu hr h ha,interior_inner,
    (low_primary hc hb hu ha hp).descend hc hb hu hr, inner_zero_left,sub_zero,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := abs_real_inner_le_norm (raised G Δ hr.radius i a) (raised G Δ hr.radius j b)
  linarith only [he,low_raised hc hb hu hr i ha hp,low_raised hc hb hu hr j hb' hp,
    sq_nonneg (‖raised G Δ hr.radius i a‖ - ‖raised G Δ hr.radius j b‖)]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
