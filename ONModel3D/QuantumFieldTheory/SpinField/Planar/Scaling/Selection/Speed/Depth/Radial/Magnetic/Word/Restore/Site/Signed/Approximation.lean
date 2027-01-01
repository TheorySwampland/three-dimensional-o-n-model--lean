module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Active

/-! Approximate the signed reader using the actual field action and retain the same coefficient for both components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}

theorem signed_approximate (hc : ConformalLaw Q Δ) (ho : SignedLaw Q)
    (hr : r < 1/2) (hw : Inside W r)
    (he : Letter.Packet.Field.Symmetry.Almost (bits ρ) Q W)
    (hn : Near Q U a W) (hm : ∀ j, MemLp (spin ψ j) 2 Q.toMeasure)
    (hψ : (Sphere.magnetic ψ).localCell) (hl : 0 < c) (hp : 0 ≤ p)
    (hq : Sphere.Positive Q Δ)
    (h : ∀ V, FiniteReadout (bits ρ) V → Near Q U a V →
      Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Height Q Δ ψ V p c b) :
    Residue Q ψ W p := by
  obtain ⟨Y,hY,hy⟩ := Letter.Packet.Field.signed_approximates hc ho hr (bits ρ)
    W hw (Letter.Packet.Field.at_origin he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.eventually hy)
  choose x hx hpair using fun n : ℕ => h (Y (n+N)) (hY _) (hN _ (Nat.le_add_left _ _))
  obtain ⟨z,hz,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  let V := fun n => Y (φ n + N)
  have hv : Approaches Q V W := by
    filter_upwards [hy] with ω hω
    exact fun a => (hω a).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  refine residue hm (hl.trans_le hz.1) fun j => Across.limit hc (hm j) hv ht
    (b := b) ?_ (fun n => ?_)
  · intro n
    rw [Function.comp_apply,abs_of_pos (hl.trans_le (hx _).1)]
    exact (hx _).2
  obtain ⟨X,hX,hhigh⟩ := hpair (φ n) j
  have heq : error ψ (V n) ((x ∘ φ) n) j =
      (Sphere.remainder X (spinRow ψ j) ((x ∘ φ) n)).apply := by
    funext ω
    rw [Sphere.remainder_apply,← hX.2]
    rfl
  rw [heq]
  exact Across.of_high hc hq ((hX.1).join (spin_local hψ j) _ _)
    ((Response.Block.second hX Q).1.join (show (spinRow ψ j).square Q from
      (hm j).integrable_sq) _ _) hp hhigh

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
