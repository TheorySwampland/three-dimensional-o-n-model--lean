module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! A uniform eighth moment and weak convergence suffice for the fourth moment comparison in the real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open scoped BoundedContinuousFunction

variable {G : Reference.Source} {X Y : Sphere.Row}
    {I : Type*} {l : Filter I} {P : I → FieldLaw 2} {F : I → Reference.Source}

private theorem tail (x : ℝ) {M : ℝ} (hM : 0 < M) :
    x^4 ≤ min (x^4) M + M⁻¹ * x^8 := by
  by_cases h : x^4 ≤ M
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hM.le) (by positivity))
  rw [min_eq_right (not_le.mp h).le]
  refine le_add_of_nonneg_of_le hM.le ?_
  rw [← div_eq_inv_mul,le_div_iff₀ hM]
  exact (mul_le_mul_of_nonneg_left (not_le.mp h).le
    (show 0 ≤ x^4 by positivity)).trans_eq (by ring)

theorem fourth_bound (hQ : Reference.Generates G Q) (hp : Tendsto P l (𝓝 Q))
    (hg : ∀ᶠ i in l, Reference.Generates (F i) (P i)) (hw : PowerBound l F)
    (ψ : RealTest) : ∀ᶠ i in l, fourth (P i) ψ ≤ fourth Q ψ + 1 := by
  let f := componentTest (N := 2) 0 ψ
  let X := fun ω : Field 2 => ω f
  obtain ⟨C,hC⟩ := hw f 4
  let M := 2*|C|+1
  have hM : 0 < M := by unfold M; positivity
  let y := fun ω => min (X ω ^ 4) M
  have hy : Continuous y := ((continuous_eval_const f).pow 4).min continuous_const
  have hlo (ω) : 0 ≤ y ω := le_min (by positivity) hM.le
  have hhi (ω) : y ω ≤ M := min_le_right _ _
  let Y := BoundedContinuousFunction.mkOfBound (⟨y,hy⟩ : C(Field 2,ℝ)) M (by
    intro x z
    change dist (y x) (y z) ≤ M
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hlo x,hlo z,hhi x,hhi z])
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp Y
  have h₀ : Integrable (fun ω => X ω ^ 4) Q.toMeasure := by
    simpa only [Fin.prod_const] using products hQ 4 (fun _ => f)
  have h₁ : (∫ ω, Y ω ∂Q.toMeasure) ≤ fourth Q ψ :=
    integral_mono (Y.integrable (μ := Q.toMeasure)) h₀ (fun _ => min_le_left _ _)
  filter_upwards [hg,hC,ht.eventually_le_const (lt_add_of_pos_right _ (by norm_num :
    (0:ℝ) < 1/2))] with i hi hc hu
  have h₂ : Integrable (fun ω => X ω ^ 8) (P i).toMeasure := by
    simpa only [Fin.prod_const] using products hi 8 (fun _ => f)
  have he : fourth (P i) ψ ≤ ∫ ω, Y ω + M⁻¹ * X ω ^ 8 ∂(P i).toMeasure :=
    integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      ((Y.integrable (μ := (P i).toMeasure)).add (h₂.const_mul _)) (.of_forall fun ω => tail _ hM)
  rw [integral_add (Y.integrable (μ := (P i).toMeasure)) (h₂.const_mul _),integral_const_mul] at he
  have hl : M⁻¹ * (∫ ω, X ω ^ 8 ∂(P i).toMeasure) ≤ 1/2 := by
    unfold X
    rw [hi.moment,← div_eq_inv_mul,div_le_iff₀ hM]
    change iteratedDeriv 8 (F i f) 0 ≤ 1/2 * (2 * |C| + 1)
    change iteratedDeriv 8 (F i f) 0 ≤ C at hc
    linarith only [hc,le_abs_self C]
  linarith only [h₁,he,hl,hu]

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
