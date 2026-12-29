module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Metric

/-! Pass the numerator and denominator of a local response through
the same positive source approximation. The test against the tilted
law need only be square integrable before tilting. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter Real Set
open scoped Topology

variable {μ : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))

include hm in
theorem window_limit {q : ℕ → RealTest} (hq : ∀ n, Collision.Window (q n))
    {X : Lp ℝ 2 μ.toMeasure} (hx : Tendsto (fun n => valued hu (q n)) atTop (𝓝 X))
    {Y g : Field 2 → ℝ} (he : ⇑X =ᵐ[μ.toMeasure] Y)
    (hy : ∀ t, Integrable (fun ω => exp (t * Y ω)) μ.toMeasure) (hg : MemLp g 2 μ.toMeasure) :
    Tendsto (fun n => ∫ ω, g ω * exp ((c • ω) (componentTest 0 (q n))) ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, g ω * exp (Y ω) ∂μ.toMeasure)) := by
  have hn := (hx.norm.pow 2).const_mul 2
  obtain ⟨B,hB⟩ := hn.isCompact_insert_range.bddAbove
  have hb (n) : 2 * ‖valued hu (q n)‖^2 ≤ B :=
    hB (mem_insert_of_mem _ (mem_range_self n))
  have bound := fun n t => window_exponential hu hm (hq n) (hb n) t
  choose u hu' hl using bound
  have mem (t : ℝ) : MemLp (fun ω => exp (t * X ω)) 2 μ.toMeasure := by
    have hm' := (Lp.stronglyMeasurable X).measurable
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (hy (2*t)).congr ?_
    filter_upwards [he] with ω hw
    rw [hw,sq,← exp_add,← two_mul,← mul_assoc]
  let a := fun n => u n 1
  let b := (mem 1).toLp _
  have ha (n) : ⇑(a n) =ᵐ[μ.toMeasure] fun ω => exp (valued hu (q n) ω) := by
    exact (hu' n 1).trans (.of_forall fun ω => congrArg exp (one_mul _))
  have h1 : ⇑b =ᵐ[μ.toMeasure] fun ω => exp (X ω) := by
    exact (mem 1).coeFn_toLp.trans (.of_forall fun ω => congrArg exp (one_mul _))
  have ht : Tendsto a atTop (𝓝 b) :=
    exp_converges hx (fun n => hl n 2) ha h1 (fun n => hu' n 2) (mem 2).coeFn_toLp
  refine integral_converges ht (fun n => ?_) ?_ hg
  · filter_upwards [ha n,valued_ae hu (q n)] with ω h₁ h₂
    rw [h₁,h₂]
  · filter_upwards [h1,he] with ω h₁ h₂
    rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
