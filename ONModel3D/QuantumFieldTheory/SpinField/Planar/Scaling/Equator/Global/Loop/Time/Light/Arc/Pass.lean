module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Limit

/-! Pass to the boundary integral using only a row bound at the ends
and compact convergence on open half-plane arcs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter Set
open scoped Real Topology

variable {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℂ} {F : ℂ → ℂ} {C r : ℝ}

theorem pass_mass
    (hc : 0 ≤ C) (hr : 0 < r) (hf : ∀ i, Differentiable ℂ (f i))
    (hF : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hb : ∀ᶠ i in l, ∀ z : ℂ, 0 ≤ z.im → ‖f i z‖ ≤ C)
    (hl : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} → TendstoUniformlyOn f F l K) :
    Tendsto (fun i => mass (f i) r) l (𝓝 (mass F r)) := by
  apply integrate (C := C) (F := fun i θ => f i (circleMap 0 r θ))
    (G := fun θ => F (circleMap 0 r θ)) (fun i => (hf i).continuous.comp (continuous_circleMap _ _))
    (hF.comp (continuous_circleMap 0 r).continuousOn (fun _ h => arc_im hr h)) hc
  · exact hb.mono fun i hi θ hθ => hi _ (arc_im hr hθ)
  exact fun _ _ ha hb' hab => uniform hr ha hb' hab hl

theorem pass_weight
    (hc : 0 ≤ C) (hr : 0 < r) (hf : ∀ i, Differentiable ℂ (f i))
    (hF : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hb : ∀ᶠ i in l, ∀ z : ℂ, 0 ≤ z.im → ‖f i z‖ ≤ C)
    (hl : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} → TendstoUniformlyOn f F l K) :
    Tendsto (fun i => weight (f i) r) l (𝓝 (weight F r)) := by
  have ht : Continuous fun θ => circleMap 0 1 θ * Complex.I :=
    (continuous_circleMap 0 1).mul continuous_const
  apply integrate (C := C)
    (F := fun i θ => f i (circleMap 0 r θ) * (circleMap 0 1 θ * Complex.I))
    (G := fun θ => F (circleMap 0 r θ) * (circleMap 0 1 θ * Complex.I))
    (fun i => ((hf i).continuous.comp (continuous_circleMap _ _)).mul ht)
    ((hF.comp (continuous_circleMap 0 r).continuousOn (fun _ h => arc_im hr h)).mul ht.continuousOn)
    hc
  · filter_upwards [hb] with i hi θ hθ
    rw [norm_mul, norm_mul, norm_circleMap_zero,abs_one,Complex.norm_I,mul_one,mul_one]
    exact hi _ (arc_im hr hθ)
  intro a b ha hb' hab
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform hr ha hb' hab hl) ε hε]
    with i hi θ hθ
  rw [dist_eq_norm, ← sub_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero,abs_one,mul_one,← dist_eq_norm]
  exact hi θ hθ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
