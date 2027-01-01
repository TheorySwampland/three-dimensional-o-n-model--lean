module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Printed

/-! Check the unit conversion on each single surrounding monomial against the raw samples. The holomorphic maps preserve multiplication, so the surrounding coefficients remain arbitrary. -/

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

local notation "S" => Grade.Raw t b η C A Δ

open Scaling.Selection.Letter.Period.Magnetic.Short (locations)
open Network.Flow.Joint.Detect (tiny tiny_legal lattice)

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem raw_changes (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p)
    (v w : Atlas.Space) (f : Leg → Spacing) :
    Changes (induced e.L v w) f (multiplier e.d f) := by
  intro y a
  induction a using AddMonoidAlgebra.induction_on with
  | of m =>
    change induced e.L v w ((AddMonoidAlgebra.single m 1) * token (Curve r) y) =
      induced e.L v w ((AddMonoidAlgebra.single m 1) * _)
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    refine sampled e.pos hu ?_
    filter_upwards [hp,e.small hu] with i hi hx
    obtain ⟨p,hi⟩ := hi
    have ha := translated (e.raw_aligned hf p hi hx) v w
    have he := induced_changes p.K p.δ f v w y (AddMonoidAlgebra.single m 1)
    rw [mul_smul_comm,map_smul,smul_eq_mul] at he
    rw [map_mul (read (r := r) (u i)),token_read ha,token_read ha,
      multiplier_read,e.real _ hx,← hi.1]
    exact he
  | add _ _ hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
  | smul _ _ hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
