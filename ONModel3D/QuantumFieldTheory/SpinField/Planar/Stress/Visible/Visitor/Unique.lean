module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Elimination

/-!
# A unique coefficient for a neutral primary

The antipodal two-spin reading detects either component of the bare
reference tensor. Neutrality of one component of a candidate tensor
propagates to its whole orthogonal remainder. Its coefficient is
therefore unique and works simultaneously for all nine entries.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical NonGaussian Scaling Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial Insertion.Radial.Mirror Stress.Visible.Spin
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {U : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ B : ℝ} {c : Part}
    {W T : Stress.Visible.Spin.Family (Primary (magneticExtension K) Δ 3)}

theorem bare_component_ne (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hw : values W = WardFlux.Single.tensor K Δ (Shear.bareUnit Δ)) (c : Part) :
    Mirror.component c W ≠ 0 := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  intro he
  have hv := reference_visible hν hS h hw c
  rw [he] at hv
  have hz := hv.target_zero hc ho ![0,0] (rayConfig_injective c zero_lt_one)
  rw [← bareProbe, bare_target hν hS h hB c _ (rayConfig_injective c zero_lt_one)] at hz
  have hm := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero hB (Shear.bareUnit_ne (one_half_pos.trans h.lower)))
  have hr := magneticProbe_ray hν hS h hB hb c zero_lt_one
  rw [hm, zero_div, mul_zero] at hr
  norm_num at hr

private theorem component_of_entries {d : ℝ} (c : Part) (he : ∀ i j, T i j = d • W i j) :
    Mirror.component c T = d • Mirror.component c W := by
  apply sub_eq_zero.mp
  rw [← residual_component]
  have hz : residual T W d = 0 :=
    funext fun i => funext fun j => sub_eq_zero.mpr (he i j)
  rw [hz]
  cases c <;> simp [Mirror.component]

theorem unique_primary_coefficient (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ho : BoundedOrbit (magneticExtension K) Δ)
    (hW : Stress.Visible.Spin.Covariant (angles hc ho 3) W)
    (hw : values W = WardFlux.Single.tensor K Δ (Shear.bareUnit Δ))
    (hT : Stress.Visible.Spin.Covariant (angles hc ho 3) T)
    (hn : Neutral (Mirror.component c T)) :
    ∃! d : ℝ, ∀ i j, T i j = d • W i j := by
  have hr := residual_neutral hc ho hT hW hn (reference_neutral hν hS h hw c)
    (Mirror.projection T W)
  have hz := single_multiplicity hν hS h ht hB hb hc ho W _ hW hw
    (residual_covariant hT hW _) (residual_orthogonal hT hW) hr
  have he (i j) : T i j = Mirror.projection T W • W i j := sub_eq_zero.mp (hz i j)
  refine ⟨_,he,fun d hd => ?_⟩
  exact smul_left_injective ℝ (bare_component_ne hν hS h hB hb hw c)
    ((component_of_entries c hd).symm.trans (component_of_entries c he))

/-- A single cubic component of a neutral primary determines its
coefficient against the original six-pair splitting. -/
theorem unique_component (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    {x : Space (magneticExtension K) Δ} (hx : x ∈ Primary (magneticExtension K) Δ 3)
    (hs : Sector c x) (hn : Neutral x) :
    ∃! d : ℝ, x = d • Shear.stressState (magneticExtension K) Δ
      (Shear.bareUnit Δ) (Fixed.polarization c) := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h
    (fun m l y _ => congrFun (magneticExtension_spin K m l) y) hc
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc ho
    (WardFlux.Single.weak_tensor hν hS h (Shear.bareUnit Δ))
  obtain ⟨T,hT,he,_⟩ := hs.tensor hc ho hx
  rw [← he] at hn ⊢
  rw [← reference_component hν hS h hw c]
  obtain ⟨d,hd,_⟩ := unique_primary_coefficient hν hS h ht hB hb hc ho hW hw hT hn
  have hu := component_of_entries c hd
  exact ⟨d,hu,fun _ hy => smul_left_injective ℝ (bare_component_ne hν hS h hB hb hw c)
    (hy.symm.trans hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
