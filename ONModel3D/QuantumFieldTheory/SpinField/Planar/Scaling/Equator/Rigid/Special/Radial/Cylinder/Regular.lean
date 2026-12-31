module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Gradient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity in the two open slabs and on the closed transverse annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder

open Filter Set MeasureTheory
open scoped Topology ContDiff

open QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge density enlarge Decays)

variable {s b₀ b₁ q d : ℝ} {T : Point 2 → Tensor} {V : Point 2 → Point 2}

private theorem current_continuous {y : Point 2} (hT : ContinuousAt T y) (hV : Continuous V) :
    ContinuousAt (current T V) y := by
  refine continuousAt_pi.mpr fun i => ?_
  exact tendsto_finsetSum _ fun j _ =>
    (((continuous_apply j).comp hV).continuousAt.mul
      (continuousAt_pi.mp (continuousAt_pi.mp hT i) j))

theorem continuous_point {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℂ => point (f p.1) p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_im.comp continuous_snd
  · exact Complex.continuous_re.comp continuous_snd
  · exact hf.comp continuous_fst

private theorem reads {f : ℝ → ℝ} (hf : Continuous f) (hV : Continuous V)
    (ht : ∀ τ ∈ Ioc 0 (9*d/8), ∀ z, ContinuousAt T (point (f τ) z)) :
    Regular q d (fun τ z => current T V (point (f τ) z)) := by
  intro τ hτ hτ' z _ i
  exact continuousAt_pi.mp ((current_continuous (ht τ ⟨hτ,hτ'⟩ z) hV).comp (x := (τ,z))
    (f := fun p : ℝ × ℂ => point (f p.1) p.2) (continuous_point hf).continuousAt) i

private theorem window (hd : 0 < d) (hd' : d ≤ s/50)
    {τ : ℝ} (ht : τ ∈ Ioc 0 (9*d/8)) :
    ∃ r, 0 < r ∧ r ≤ s/50 ∧ r/2 < τ ∧ τ < 2*r := by
  rcases le_total τ d with h | h
  · exact ⟨τ,ht.1,h.trans hd',by linarith [ht.1],by linarith [ht.1]⟩
  · exact ⟨d,hd,hd',by linarith,by linarith [ht.2]⟩

theorem regular_below (q : ℝ) (hd : 0 < d) (hd' : d ≤ s/50) (hv : Continuous V)
    (hl : ∀ r, 0 < r → r ≤ s/50 → Flat T V (lower s r)) : Regular q d (below T V s) := by
  refine reads (f := fun t => s-t) (continuous_const.sub continuous_id) hv ?_
  intro τ hτ z
  obtain ⟨r,hr,hr',h₁,h₂⟩ := window hd hd' hτ
  refine (hl r hr hr').continuous _ ?_
  change r/2 < s-(s-τ) ∧ s-(s-τ) < 2*r
  constructor <;> linarith

theorem regular_above (q : ℝ) (hd : 0 < d) (hd' : d ≤ s/50) (hv : Continuous V)
    (hu : ∀ r, 0 < r → r ≤ s/50 → Flat T V (upper s r)) : Regular q d (above T V s) := by
  refine reads (f := fun t => s+t) (continuous_const.add continuous_id) hv ?_
  intro τ hτ z
  obtain ⟨r,hr,hr',h₁,h₂⟩ := window hd hd' hτ
  refine (hu r hr hr').continuous _ ?_
  change r/2 < (s+τ)-s ∧ (s+τ)-s < 2*r
  constructor <;> linarith

theorem edge_bound {f : ℝ → ℝ} (hf : Continuous f) (hq : s ≤ q) (h₀ : b₀ < 2*s)
    (h₁ : b₁ < 2*s) (hv : Continuous V) (ho : Flat T V (outside s b₀ b₁)) (d : ℝ) :
    ∃ M, EdgeBound q d (fun τ z => current T V (point (f τ) z)) M := by
  let Z := {z : ℂ | 4*q ≤ ‖z‖} ∩ Metric.closedBall 0 (5*q)
  have hk : IsCompact Z :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  let F (p : ℝ × ℂ) := current T V (point (f p.1) p.2)
  have hc : ContinuousOn F (Icc 0 (9*d/8) ×ˢ Z) := by
    intro p hp
    let y := point (f p.1) p.2
    have hz : 4*q ≤ ‖transverse y‖ := hp.2.1
    have hy : y ∈ outside s b₀ b₁ := by
      have ht := transverse_le (y - s • QFTInfra.CFT.axis 2)
      rw [transverse_sub,← dist_eq_norm] at ht
      exact ⟨by linarith [transverse_le y],by linarith⟩
    exact ((current_continuous (ho.continuous _ hy) hv).comp
      (f := fun p : ℝ × ℂ => point (f p.1) p.2) (continuous_point hf).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn hc
  refine ⟨M,fun τ ht ht' z hz hz' i _ => ?_⟩
  exact (norm_le_pi_norm (F (τ,z)) i).trans
    (hM (τ,z) ⟨⟨ht.le,ht'⟩,hz,mem_closedBall_zero_iff.mpr hz'⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder
end
