module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Registered

/-! The ordinary moments determine both the mixed-graph scalar at every pole and the printed strong sheet along a raw sequence. -/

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

open Scaling.Selection.Letter.Period.Magnetic.Print (canonical_printed same)

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem raw_graph (hf : Fit F) (p : S) (hp : Fits Y D δ x p)
    (hx : |x| < r) (v : Atlas.Space) (g : Graph) :
    read x (g.value v b e.L e.V F) = g.value v b p.L p.D F := by
  have h := Acceleration.Start.Stitch.graph_aligned b v (e.raw_aligned hf p hp hx) F g e.V
  rw [e.raw_change p hp hx] at h
  exact h

theorem raw_printed (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p) :
    b.Printed e.L e.V F e.U := by
  intro y hy ht
  refine sampled e.pos hu ?_
  filter_upwards [hp,e.small hu] with i hi hx
  obtain ⟨p,hi⟩ := hi
  have he := (e.raw_aligned hf p hi hx).printed (canonical_printed b F e.L e.V)
  rw [e.raw_change p hi hx] at he
  rw [e.scalar y _ hx,← hi.2.1]
  exact same p.printed he hy ht

theorem raw_estimate (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Fits Y D δ (u i) p) (hz : z ∈ domain r) :
    Mixed.Terminal.Estimate b e.L e.V F (evaluate r z) (Mixed.Magnetic.base t η)
      (Mixed.Magnetic.mark t η) (Mixed.Magnetic.height (sheetBound t η (Y 0)) η)
      (Mixed.Magnetic.slope F η) (fun _ => True) := by
  intro y hy ht _
  change ‖point z (e.L (b.state e.L e.V F y))‖ ≤ _
  rw [← b.state_eq e.L e.V (e.raw_printed hf hu hp) hy ht]
  have hc := zero_le_one.trans (sheetBound_one t η (Y 0))
  refine le_trans ?_ (Mixed.Magnetic.scalar_le (v := y) hc t η)
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le t.one) _),mul_comm]
  exact e.paid y z hz

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
