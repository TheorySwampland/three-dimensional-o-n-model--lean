module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.First.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Split
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A restricted first-band transfer has a common cubic inverse
budget and inherits the near-center readout. The same normalization
is used on the forward transfer and on the low coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace First

variable {V E U Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {T : V →L[ℝ] V} {Q : V →L[ℝ] E} {S : E →L[ℝ] V}
    {L : E ≃L[ℝ] E} {K h : ℝ}

theorem Layer.recover (w : Layer T Q S L K h) (p : Section E U)
    (hp : ‖p.push‖ ≤ 1) {R : U ≃L[ℝ] U} (he : ∀ x, p.push (R x) = L (p.push x))
    (hk : 1 ≤ K) {b Δ γ t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (hc : t*b^(3-Δ) ≤ 2)
    (hh : h ≤ b^(-γ)) (hl : ∀ x, p.pull x = 0 → ‖L x‖ ≤ b^(-γ) * ‖x‖) :
    ∃ w' : Layer (t • T) (p.pull.comp Q) (S.comp p.push)
        (normalize R t ht) (2*K*overhead Q S) (b^(-(3+γ-Δ))),
      w'.A = w.A.comp p.push := by
  have hk' := zero_le_one.trans hk
  refine ⟨⟨w.A.comp p.push,?_,?_,?_,fun _ hx => w.normalized p hk' hb ht hc hh hl hx⟩,rfl⟩
  · intro x
    simp only [ContinuousLinearMap.comp_apply,w.read,p.identity]
  · intro x
    change t • T (S (p.push x)) = w.A (p.push (t • R x))
    rw [map_smul,he,map_smul,w.low]
  refine (w.A.opNorm_comp_le _).trans
    (((mul_le_of_le_one_right (norm_nonneg w.A) hp).trans w.cost).trans ?_)
  have hu : 1 ≤ overhead Q S := by
    unfold overhead
    linarith only [mul_nonneg (norm_nonneg S) (norm_nonneg Q),norm_nonneg Q]
  exact (by linarith : K ≤ 2*K).trans (le_mul_of_one_le_right (by positivity) hu)

theorem Layer.near (w : Layer T Q S L K h) (p : Section E U)
    (hp : ‖p.push‖ ≤ 1) (hr : ‖p.pull‖ ≤ 1) (he : ‖1 - Q.comp w.A‖ ≤ 1/2) :
    ‖1 - (p.pull.comp Q).comp (w.A.comp p.push)‖ ≤ 1/2 :=
  p.low_bound Q w.A hp hr he

end First

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
