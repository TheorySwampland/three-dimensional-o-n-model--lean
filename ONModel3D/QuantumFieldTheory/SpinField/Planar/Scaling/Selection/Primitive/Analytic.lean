module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Weak
public import UniqueCFT.Analysis.Rigidity.Chain.WeakRelative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An analytic drift admits sufficiently accurate weak primitives with
uniform gain and loss constants. Neither a rank bound nor an ambient
contraction is needed for this estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Metric UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The same potential realizes the integral estimate, the power bound
and the gain on inexact steps. Its domain may shrink with the requested
accuracy. -/
theorem weak_primitive_of_analytic (h : Relative G f) (hf : AnalyticAt ℝ f 0) :
    ∃ (a L : ℝ), 0 < a ∧ 0 < L ∧ ∀ ε > (0:ℝ),
      ∃ (U : E → ℝ) (C D δ r : ℝ), 2*C ≤ ε ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < r ∧
        WeakPrimitive (ball (0:E) r) (fun x => ‖f x‖) (paired G f) U C ∧
        (∃ M, LipschitzOnWith M U (ball (0:E) r)) ∧
        (∀ x ∈ ball (0:E) r, |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
        (∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
          |U y - U x - ∫ t in (0:ℝ)..1, paired G f (x + t • (y-x)) (y-x)| ≤
            2*C * (∫ t in (0:ℝ)..1, ‖f (x + t • (y-x))‖) * ‖y-x‖) ∧
        ∀ᶠ z : E × E in 𝓝 (0,0),
          a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1 := by
  obtain ⟨K,_,R,hR,hb⟩ := h.ball
  obtain ⟨k,hk,hp⟩ := h.positive
  let κ := k/2
  have hκ : 0 < κ := half_pos hk
  have hw : ∀ᶠ x in 𝓝 (0:E), ‖paired G f x‖ ≤ K*‖f x‖ :=
    Eventually.mono (closedBall_mem_nhds _ hR) (hb R le_rfl).1
  have hpos := (paired_pos h.field.continuousAt hk hp).mono fun x hx => hx (f x)
  have hd := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hs := smallPair_of_flat hd (paired_flat h.field hd h.vanishes)
    (show 0 < κ/24 by positivity)
  refine ⟨κ/2,κ/4+K^2/κ,by positivity,by positivity,?_⟩
  intro ε hε
  obtain ⟨U,C,D,δ,r,hC,hD,hδ,hδ',hr,hu,hl,hsize,hint⟩ :=
    primitive_of_weak_local h hf (h.local_weak hf) (lt_min hε (show 0 < κ/96 by positivity))
  obtain ⟨he,hc⟩ := le_min_iff.mp hC
  exact ⟨U,C,D,δ,r,he,hD,hδ,hδ',hr,hu,hl,hsize,hint,
    hu.gain_of_small (ball_mem_nhds _ hr) hs hκ (by linarith only [hc]) hw hpos⟩

/-- The two bounds used for the signed power length argument. -/
theorem potential_of_analytic (h : Relative G f) (hf : AnalyticAt ℝ f 0) :
    ∃ (U : E → ℝ) (a L D δ : ℝ), 0 < a ∧ 0 < L ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) ∧
      (∀ᶠ z : E × E in 𝓝 (0,0),
        a * ‖f z.1‖ ^ 2 - L * ‖z.2-z.1-f z.1‖ ^ 2 ≤ U z.2 - U z.1) := by
  obtain ⟨a,L,ha,hL,hp⟩ := weak_primitive_of_analytic h hf
  obtain ⟨U,_,D,δ,r,_,hD,hδ,hδ',hr,_,_,hsize,_,hgain⟩ := hp _ one_pos
  exact ⟨U,a,L,D,δ,ha,hL,hD,hδ,hδ',Eventually.mono (ball_mem_nhds _ hr) hsize,hgain⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
