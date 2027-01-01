module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Uniform

/-! Changing the pole and inserting a leg both commute with evaluation of the same magnetic algebra. Compatibility on every valid configuration follows by analytic uniqueness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network Network.Flow Network.Flow.Mark
open Scaling.Selection.Letter.Period.Magnetic.Print (change)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {η : Wide} {Y : ℝ → Table.Map F.Tone} {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {δ : ℝ → ℝ} {Δ : ℝ}

open Spherical Spherical.Mixed Spherical.Mixed.Terminal
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Critical (Spacing)

variable {b : Book κ} {C A : ℝ} {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {v w : Atlas.Space}

variable {L : Mark.Space (Curve r) →ₗ[Curve r] Curve r}
    {U : Mark.Space ℝ →ₗ[ℝ] ℝ}

theorem translated (h : Aligned (read x).toRingHom L U) (v w : Atlas.Space) :
    Aligned (read x).toRingHom (induced L v w) (induced U v w) := by
  refine ⟨h.scalar,fun y => ?_⟩
  simp only [moment,induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,lift_word]
  exact h.moment _

theorem token_read (h : Aligned (read x).toRingHom L U) (m : Multiset Leg) (y : Leg) :
    read x (L ((AddMonoidAlgebra.single m 1) * token (Curve r) y)) =
      U ((AddMonoidAlgebra.single m 1) * token ℝ y) := by
  have he := h.product id (m + {y})
  simp only [Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id] at he
  simp only [token,Speed.Depth.Radial.Magnetic.Word.Cut.Free.token,
    AddMonoidAlgebra.single_mul_single,one_mul]
  exact he

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem compatible (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : Grade.Sample t b η C A Δ, Matches Y D δ (u i) p)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    Mixed.Magnetic.Compatible e.L (induced e.L v w) v w := by
  intro y hy
  refine sampled e.pos hu ?_
  filter_upwards [hp,e.small hu] with i hi hx
  obtain ⟨p,hp⟩ := hi
  have ha := e.aligned hf p hp.1 hp.2.1 hx
  exact ((translated ha v w).moment y).trans
    ((Mixed.Magnetic.agree p.data.conformal hv hw y hy).trans (ha.moment y).symm)

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
