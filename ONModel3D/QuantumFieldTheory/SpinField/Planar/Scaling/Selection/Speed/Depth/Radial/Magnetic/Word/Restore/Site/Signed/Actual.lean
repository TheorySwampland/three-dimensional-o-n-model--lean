module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Signed.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Moment

/-! Supply the signed arc from the same compact physical data at the fixed orthogonal source. -/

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
open Equator.Rigid (normalizedLaw normalizedKernel)
open Network.Flow

variable {G : Reference.Source} {X Y : Sphere.Row}
    {I : Type*} {l : Filter I} {P : I → FieldLaw 2} {F : I → Reference.Source}
    {k : I → Kernel 2} {δ : I → ℝ} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

theorem signed_arc [l.IsCountablyGenerated] (s : Spectrum Q Δ)
    (hQ : Reference.Generates G (normalizedLaw Q)) (hB : Base (normalizedLaw Q))
    (hg : ∀ᶠ i in l, Reference.Generates (F i) (P i))
    (h : ∀ᶠ i in l, Physical Q p C (F i) (P i) (k i) (δ i))
    (ho : ∀ᶠ i in l, SignedLaw (P i))
    (ht : Tendsto P l (𝓝 (normalizedLaw Q)))
    (hd : Tendsto δ l (𝓝 Δ)) (hp : PointLimit l k (normalizedKernel Q))
    (hb : KernelBound l k) (ha : Heights l k δ Q Δ) (ψ : RealTest) :
    SignedArc l Q Δ ψ P δ := by
  have hi := (hg.and h).mono fun _ hh => (realized hh.2 hB hh.1).2
  have hw := power_bound ((hg.and h).mono fun _ hh => ⟨hh.1,hh.2.experiment⟩)
  refine ⟨hd,fourth_bound hQ ht hg hw ψ,k,F,hp,
    compact_of_kernel hd (hi.mono fun _ hh => hh.conformal) hb,
    arbitrary s hi hd hp ha,?_⟩
  exact hg.and (hi.and ho)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
