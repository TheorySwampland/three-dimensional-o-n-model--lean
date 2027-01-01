module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Printed

/-! Obtain one exact printing on the entire complex disk by testing on the actual real samples, including the same inverse matrix. -/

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

open Scaling.Selection.Letter.Period.Magnetic.Short (locations units)
open Scaling.Selection.Letter.Period.Magnetic.Print (Aligned)
open Network.Flow.Joint.Detect (tiny tiny_legal lattice)
open Critical (Spacing)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_single)

variable {b : Book κ} {C A : ℝ} {w : Flow.Family}

local notation "S" => Grade.Sample t b η C A Δ

open Scaling.Selection.Letter.Period.Magnetic.Print (canonical canonical_printed same)

variable {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}

def Matches (Y : ℝ → Table.Map F.Tone) (D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ))
    (δ : ℝ → ℝ) (x : ℝ) (p : S) : Prop :=
  p.δ = δ x ∧ p.x = Y x ∧ p.D = (D x).toLinearMap

namespace Input

variable (e : Input t η Y D δ Δ r)

theorem change_eq (p : S) (hp : Matches Y D δ x p) (hx : |x| < r) :
    change (read x).toRingHom e.V = p.D := (e.dual _ hx).trans hp.2.2.symm

theorem printed_at (hf : Fit F) (p : S) (hp : Matches Y D δ x p) (hx : |x| < r)
    (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w) :
    read x (e.U w) = read x (canonical b F e.L e.V w) := by
  have he := (e.aligned hf p hp.1 hp.2.1 hx).printed (canonical_printed b F e.L e.V)
  rw [e.change_eq p hp hx] at he
  rw [e.scalar w x hx,← hp.2.1]
  exact same p.printed he hw ht

include e in
omit [ℓ.NeBot] in
theorem small (hu : Tendsto u ℓ (𝓝[≠] 0)) :
    ∀ᶠ i in ℓ, |u i| < r := by
  have h := hu.mono_right nhdsWithin_le_nhds
  have hp : |(0:ℝ)| < r := by simpa only [abs_zero] using e.pos
  exact h.abs.eventually (gt_mem_nhds hp)

theorem printed (hf : Fit F) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hp : ∀ᶠ i in ℓ, ∃ p : S, Matches Y D δ (u i) p) :
    b.Printed e.L e.V F e.U := by
  intro w hw ht
  refine sampled e.pos hu ?_
  filter_upwards [hp,e.small hu] with i hi hx
  obtain ⟨p,hp⟩ := hi
  exact e.printed_at hf p hp hx hw ht

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
