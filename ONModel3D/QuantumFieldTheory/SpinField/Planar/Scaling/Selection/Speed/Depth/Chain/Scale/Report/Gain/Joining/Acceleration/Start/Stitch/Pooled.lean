module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Factor

/-! The two components of a physically separated union have independent active trees. Numeric cut labels follow the actual pooling map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

open Speed.Depth.Radial.Magnetic.Word
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree.Route (packet hit physical sample mark_injective)
variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))
    (C : Matrix κ κ J) (L H : Space J →ₗ[J] J) (F : Frame κ)

    (w Y : Atlas.Space) (g : Graph) (f : ℕ → ι)
    (hf : Fit F) (hg : Legal F.protect F.ratio.val (g.place w).2)

local notation "σ" => form (kinds (g.place w))
local notation "p₀" => Tree.data (g.place w)
local notation "r₀" => Graph.initial g w

open Spherical.Projection.Registration (Model position)
open Spherical.Projection.Registration.Patch (pair Separated)
open Spherical.Projection.Registration.Patch.Cut (left right Packed OpenAt)
variable {w g} {G : Graph} {M : Model F}
local notation "U₀" => Spherical.Projection.Registration.Patch.union g G

set_option maxHeartbeats 1100000

def send {n m : ℕ} (a : Fin n → Fin m) (i : ℕ) : ι :=
  if h : i.unpair.1 < n then f (Nat.pair (a ⟨_,h⟩).val i.unpair.2) else f i

theorem slots_send {n m : ℕ} (a : Fin n → Fin m) (i : Fin n) :
    slots (send f a) i.val = slots f (a i).val := by
  funext j
  simp only [slots,send,Nat.unpair_pair,dite_eq_left i.isLt]

local notation "f₁" => send f (left g G)
local notation "f₂" => send f (right g G)
local notation "A₀" => gather (markSet (Graph.word (U₀))) f (output b D C L H F (U₀) w Y)
local notation "A₁" => gather (markSet g.word) (f₁) (output b D C L H F g w Y)
local notation "A₂" => gather (markSet G.word) (f₂) (output b D C L H F G w Y)

include hf hg in
theorem pooled (hG : Legal F.protect F.ratio.val (G.place w).2)
    (hu : Legal F.protect F.ratio.val ((U₀).place w).2)
    (he : Mixed.Terminal.Separate F (g.place w) (G.place w)) :
    A₀ = A₁ * A₂ := by
  have hv := placed b D C L H F w Y (U₀) f hf hu
  rw [Spherical.Projection.Registration.Patch.Cut.nodes] at hv
  have h₁ := included b D C L H F w Y g (f₁) hf hg (U₀) f hu
    (fun i => ⟨left g G i,(Spherical.Projection.Registration.pool_item (Spherical.Projection.Registration.Patch.pair g G) false i).symm,
      (Spherical.Projection.Registration.pool_pole (Spherical.Projection.Registration.Patch.pair g G) false i).symm,slots_send ..⟩)
  have h₂ := included b D C L H F w Y G (f₂) hf hG (U₀) f hu
    (fun i => ⟨right g G i,(Spherical.Projection.Registration.pool_item (Spherical.Projection.Registration.Patch.pair g G) true i).symm,
      (Spherical.Projection.Registration.pool_pole (Spherical.Projection.Registration.Patch.pair g G) true i).symm,slots_send ..⟩)
  exact ((he.insert hf).graft hf.one F.ratio_ge hv h₂).unique
    (h₁.clear (fun _ _ => id) _) hf.one F.ratio_ge

include hf in
theorem separated (h₀ : Packed M g) (h₁ : Packed M G) (hs : Separated M g G)
    (hw : ‖w‖ = 1) (h₂ : OpenAt M w g) (h₃ : OpenAt M w G) :
    A₀ = A₁ * A₂ := by
  refine pooled b D C L H F Y f hf (Spherical.Projection.Registration.Patch.Cut.legal hf h₀ hw h₂) (Spherical.Projection.Registration.Patch.Cut.legal hf h₁ hw h₃)
      (Spherical.Projection.Registration.Patch.Cut.legal hf (h₀.union h₁ hs) hw (Spherical.Projection.Registration.Patch.Cut.combine h₂ h₃)) ?_
  intro i j
  have he : (U₀).Separate M.guard F.ratio.val (left g G i) (right g G j) := by
    erw [Graph.Separate,Spherical.Projection.Registration.pool_final (Spherical.Projection.Registration.Patch.pair g G) false i,
      Spherical.Projection.Registration.pool_final (Spherical.Projection.Registration.Patch.pair g G) true j,
      Spherical.Projection.Registration.pool_point (Spherical.Projection.Registration.Patch.pair g G) false i,
      Spherical.Projection.Registration.pool_point (Spherical.Projection.Registration.Patch.pair g G) true j]
    exact hs i j
  have hv := he.place (Spherical.Projection.Registration.Patch.Cut.combine h₂ h₃) (Spherical.Projection.Registration.Patch.Cut.guard hf M) hf.one F.ratio_ge hw
  erw [Spherical.Projection.Registration.Patch.Cut.pool_place (Spherical.Projection.Registration.Patch.pair g G) w false i,
    Spherical.Projection.Registration.Patch.Cut.pool_place (Spherical.Projection.Registration.Patch.pair g G) w true j] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
