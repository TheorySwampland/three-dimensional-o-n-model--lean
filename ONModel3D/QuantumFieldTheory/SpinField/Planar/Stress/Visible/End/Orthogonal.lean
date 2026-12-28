module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Orthogonal.Amplitude

/-! The reflected shear coefficient is read by a finite magnetic
packet of every positive width below one. In the small-width limit
the packet converges to the reference tensor. Orthogonality therefore
kills the amplitude and hence the complete three-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian QFTInfra.Field.CorrelationFunction
open Fixed Stress.Geometry Stress.Visible.Spin
open scoped Topology InnerProductSpace ContDiff

open WardFlux.Single (tensor)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {W J : Family (Primary (magneticExtension K) Δ 3)}

theorem amplitude_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (hw : values W = tensor K Δ B)
    (hJ : Covariant (angles hc hb 3) J) (ho : Orthogonal J W)
    (hn : Neutral (J 0 1).val) (hB : B ≠ 0)
    (hp : (active (magneticExtension K) Δ (values J)).IsPrimary (fun _ => Δ))
    (hg : IsPolarized (active (magneticExtension K) Δ (values J))) (i j : Fin 2) :
    polarizedAmplitude Δ hg i j = 0 := by
  have hu := Shear.strong_of_scaling hν hS h (polarization .shear) B
  have hs : ⟪(J 0 1).val,
      Shear.stressState (magneticExtension K) Δ B (polarization .shear)⟫_ℝ = 0 := by
    rw [← reference_component hν hS h hw]
    exact ho 0 1 0 1
  have ht : Tendsto (fun t => ⟪(J 0 1).val,
      Shear.splitState (magneticExtension K) Δ B t (polarization .shear)⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪(J 0 1).val,
        Shear.stressState (magneticExtension K) Δ B (polarization .shear)⟫_ℝ) :=
    tendsto_const_nhds.inner hu
  rw [hs] at ht
  have hl : Tendsto (fun _ : ℝ =>
      amplitude Δ B 1 * (polarizedAmplitude Δ hg 0 0 * 2 ^ (3-2*Δ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t h₀
    exact shear_packet hc hb hJ hn hp hg B h₀.1 h₀.2
  have hz := tendsto_nhds_unique tendsto_const_nhds hl
  have ha : amplitude Δ B 1 ≠ 0 := by
    have hΔ : 0 < Δ := by linarith [h.lower]
    unfold amplitude
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity))
      (mul_ne_zero (by positivity) hB)) (by positivity)
  have he : polarizedAmplitude Δ hg 0 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)).resolve_right (by positivity)
  rw [shear_colors hc hb hJ hn hp hg i j, he, ite_self]

theorem three_zero_tensor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (hw : values W = tensor K Δ B)
    (hJ : Covariant (angles hc hb 3) J) (ho : Orthogonal J W)
    (hn : Neutral (J 0 1).val) (hB : B ≠ 0)
    (hp : (active (magneticExtension K) Δ (values J)).IsPrimary (fun _ => Δ))
    (i j : Fin 2) (A : Tensor) (x y u : Point 2) (hxyz : Function.Injective ![x,y,u]) :
    active (magneticExtension K) Δ (values J) 3 ![.inr A,.inl i,.inl j] ![x,y,u] = 0 := by
  have hg := isPolarized_of_conserved (active_fields hc hb hJ).stress
  have hxy : x ≠ y := hxyz.ne (show (0:Fin 3) ≠ 1 by decide)
  have hxu : x ≠ u := hxyz.ne (show (0:Fin 3) ≠ 2 by decide)
  have hyu : y ≠ u := hxyz.ne (show (1:Fin 3) ≠ 2 by decide)
  rw [polarized_shape hp hg i j x y u hxy hxu hyu,
    amplitude_zero hν hS h hc hb hw hJ ho hn hB hp hg, zero_mul, zero_mul]

theorem three_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (_hW : Covariant (angles hc hb 3) W) (hw : values W = tensor K Δ B)
    (hJ : Covariant (angles hc hb 3) J) (ho : Orthogonal J W)
    (hn : ∀ a b, Neutral (J a b).val) (hB : B ≠ 0)
    (hp : (active (magneticExtension K) Δ (values J)).IsPrimary (fun _ => Δ))
    (i j : Fin 2) (a b : Fin 3) (x y u : Point 2) (hxyz : Function.Injective ![x,y,u]) :
    active (magneticExtension K) Δ (values J) 3
      ![.inr (Matrix.single a b 1),.inl i,.inl j] ![x,y,u] = 0 :=
  three_zero_tensor hν hS h hc hb hw hJ ho (hn 0 1) hB hp i j _ x y u hxyz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
