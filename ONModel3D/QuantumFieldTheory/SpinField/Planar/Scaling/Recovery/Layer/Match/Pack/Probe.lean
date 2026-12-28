module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp

/-! One smooth nonnegative probe shared by the initial letter
and all its translated and dilated calibration windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack

open MeasureTheory Critical QFTInfra.Foundation Scaling

structure Probe (μ : FieldLaw 2) (ψ : RealTest) : Prop where
  positive : 0 < ψ 0
  nonneg : ∀ x, 0 ≤ ψ x
  compact : HasCompactSupport ⇑ψ
  margin : ∀ x, 1/4 ≤ ‖x‖ → ψ x = 0
  normalized : second μ ψ = 1

variable {μ : FieldLaw 2} {ψ : RealTest}

theorem Probe.interior (h : Probe μ ψ) : Stair.Interior ψ :=
  fun x hx => h.margin x (le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) hx.le)

theorem second_smul (μ : FieldLaw 2) (a : ℝ) (f : RealTest) :
    second μ (a • f) = a^2 * second μ f := by
  simp only [second,← Critical.component_apply,map_smul,smul_eq_mul,mul_pow,integral_const_mul]

theorem probe (hμ : IsNondegenerate μ) : ∃ ψ : RealTest, Probe μ ψ := by
  let b : ContDiffBump (0 : Point 2) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hp : f 0 = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]
    exact b.rIn_pos.le)
  have hn : f ≠ 0 := fun he => zero_ne_one (by rwa [he] at hp)
  have hs : 0 < second μ f := hμ.2 0 f hn
  let a := (Real.sqrt (second μ f))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨a • f,?_,fun x => mul_nonneg ha.le (b.nonneg' x),?_,?_,?_⟩
  · change 0 < a * f 0
    rwa [hp,mul_one]
  · exact b.hasCompactSupport.comp_left (g := fun y => a * y) (mul_zero _)
  · intro x hx
    change a * b x = 0
    rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hx),mul_zero]
  unfold a
  rw [second_smul,inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']

theorem rescaled_probe (hμ : IsNondegenerate μ) (c : Spacing) :
    ∃ ψ : RealTest, Probe (μ.map (fun ω => c.val • ω)) ψ :=
  probe (nondegenerate_map_smul hμ c.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Pack
end
