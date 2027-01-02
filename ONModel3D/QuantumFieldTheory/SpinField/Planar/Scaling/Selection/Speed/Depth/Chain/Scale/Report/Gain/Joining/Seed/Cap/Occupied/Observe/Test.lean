module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Compare

/-! Each physical single-cell exchange sees an ordinary linear probe in the original chart. Both retained sides and the middle graph remain fixed during the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Terminal (Same)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
open Spherical.Projection.Registration.Patch.Cut (factorize)
open QFTInfra.Foundation (Point)
open Lens (View)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r U s q ζ B : ℝ}
    {v : View F c r} {M : Model F} {J g u : Graph} {hζ : 0 < ζ}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}
    {p : Grade.Raw l b η C A Δ}

namespace Fixed

variable (d : Fixed p v M J s q U B ζ hζ)
local notation "P₀" => d.table.pair
local notation "σ" => fun f : Graph => f.state v.axis b p.L p.D F

set_option maxHeartbeats 1000000 in
theorem first (hf : Fit F) (hu : 0 < U)
    (hg : Admitted v M U true J g) (ht : Admitted v M U false J u) :
    ∃ Z : Space ℝ →ₗ[ℝ] ℝ, (∀ x y, Same p.L x y → Z x = Z y) ∧
      ∀ f, Admitted v M U true J f → Separated M f g →
        (P₀) (vertex M s f * vertex M s g) (vertex M s u) = Z ((σ) f) := by
  obtain ⟨O,h₁,_,he⟩ := d.represent hf hu
  let Z := (O.flip ((σ) u)).comp (LinearMap.mulRight ℝ ((σ) g))
  refine ⟨Z,fun _ _ h => h₁ _ _ (h.mul (Same.refl p.L ((σ) g))) ((σ) u),?_⟩
  intro f ha hs
  rw [vertex_mul,he (ha.multiply hg hs) ht]
  change O ((Projection.Registration.Patch.union f g).state v.axis b p.L p.D F) _ = _
  rw [factorize b p.L p.D hf ha.1.full.toPacked hg.1.full.toPacked hs v.norm_axis
    (open_original ha) (open_original hg)]
  rfl

set_option maxHeartbeats 1000000 in
theorem second (hf : Fit F) (hu : 0 < U)
    (hg : Admitted v M U true J g) (ht : Admitted v M U false J u) :
    ∃ Z : Space ℝ →ₗ[ℝ] ℝ, (∀ x y, Same p.L x y → Z x = Z y) ∧
      ∀ f, Admitted v M U false J f → Separated M f u →
        (P₀) (vertex M s g) (vertex M s f * vertex M s u) = Z ((σ) f) := by
  obtain ⟨O,_,h₂,he⟩ := d.represent hf hu
  let Z := (O ((σ) g)).comp (LinearMap.mulRight ℝ ((σ) u))
  refine ⟨Z,fun _ _ h => h₂ _ _ (h.mul (Same.refl p.L ((σ) u))) ((σ) g),?_⟩
  intro f ha hs
  rw [vertex_mul,he hg (ha.multiply ht hs)]
  change O _ ((Projection.Registration.Patch.union f u).state v.axis b p.L p.D F) = _
  rw [factorize b p.L p.D hf ha.1.full.toPacked ht.1.full.toPacked hs v.norm_axis
    (open_original ha) (open_original ht)]
  rfl

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
