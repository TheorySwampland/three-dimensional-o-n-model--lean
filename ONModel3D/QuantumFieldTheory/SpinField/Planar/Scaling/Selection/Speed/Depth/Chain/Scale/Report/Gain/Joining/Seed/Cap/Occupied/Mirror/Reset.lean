module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pitch

/-! Keep the given direct physical trial unchanged when matching its ambient lattice to a prescribed pressure depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Network Network.Flow Finset
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial.Place (Invariant act compose)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose product_normal separate_eq)
open Slot (Mass Local)
open Mark.Tree (nodes)
open Precision.Visit (chartLayout dilation_width dilation)
open Recovery.Layer.Match
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F : Frame κ} {o : F.Tables}
    {n m ℓ N H : ℕ} {V : Finset Site} {b d u : ℝ}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {L : Layout F u b n} {T : Layout F u d n}

open Precision.Chart.Child (display)
open Precision.Probe (Direct)
open Precision.Visit (border)
variable {M : ℕ} (ℓ : ℕ) (hs : (Slot.scale F ℓ).val/2 < 1/2)
local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Acceleration.Support.Space F (r₀/2) r₀ {0}

theorem reset (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) => E₀) ℝ}
    (hO : Direct θ hA o ℓ hs M O)
    (hW : box M ⊆ box H)
    (h₂ : (Recovery.Letter.Bump.mesh H).val ≤ (Slot.scale F ℓ).val)
    (hq : ∃ p : ℤ, (Recovery.Letter.Bump.mesh H).val = F.period^p)
    (hd : Precision.Visit.radius M H < 1/2) :
    O = display ℓ θ hA hs (chartLayout ℓ hW h₂ hq (border hW))
      (Cylinder.read hA hd θ o (F.slice o θ.width)) := by
  obtain ⟨N,hV,h₁,hp,hb,rfl⟩ := hO
  exact same_display ℓ hV hW h₁ h₂ hp hq (border hV) (border hW) hA hs hi hb hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
