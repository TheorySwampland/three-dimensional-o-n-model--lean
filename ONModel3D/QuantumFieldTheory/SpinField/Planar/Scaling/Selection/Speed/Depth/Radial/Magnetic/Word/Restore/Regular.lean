module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Field.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Uniform
import Mathlib.Tactic.Linarith

/-! Evaluate the uniform regular-family estimate with the same reader in the gap, sparse product bound and measured law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Chain.Scale.Report.Gain
open Joining
open Joining.Packet.Signed.Restart (Bundle)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Survey (shell thickness)
open Contact (marks stationaryPoint)
open Meet.Mixing (mean)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

variable {A κ I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {F : Frame κ} {b : Book κ} {l : Filter I}
    {P : I → FieldLaw 2} {δ : I → ℝ} {H : I → Reference.Source}
    {q : I → Letters (A × Tag.Bits)} {k : I → Critical.Interaction.Kernel 2}
    {A₀ : Seminorm ℝ (SpinTest 2)} {Q : FieldLaw 2} {D : ℝ}
    {U : Reader (A × Tag.Bits)} {W : I → Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
    {z u h τ ε : ℝ}

variable {ψ : RealTest} {p σ L lo hi a t η r D₀ : ℝ}

set_option maxHeartbeats 1700000 in
theorem regular (hreg : SiteData.PricedFamily ψ p σ L lo hi m g K b ε F)
    (hp : p ≤ 1) (hσ : 0 < σ) (ha : τ ≤ a) (he : β = bits α)
    (hG : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (hb : ∀ᶠ i in l, Bundle (P i) (δ i) K (q i) β U (W i) z u h τ)
    (hr : ∀ᶠ i in l, Restores (P i) (fun n => fine (δ i) n (W i)))
    (hm : ∀ᶠ i in l, Product.Markov (P i))
    (hd : ∀ᶠ i in l, Spherical.Data (P i) (k i) (δ i) ∧
      Critical.Interaction.UnitTwoPoint (k i) (δ i) ∧ Spherical.Smooth (k i))
    (hs : ∀ᶠ i in l, 0 < δ i ∧ δ i + σ ≤ p ∧ SiteData.Supports (P i) (δ i) ψ U α a lo hi p L)
    (ht : 4 ≤ t) (hη : 0 < η) (h₀ : 0 < r) (h₁ : t^2 * r < 1) (hD₀ : 0 ≤ D₀)
    (hsp : ∀ᶠ i in l, Product.Paid (q i) t η r D₀) :
    ∃ B ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∃ M ≥ (0:ℝ), ∃ c > (0:ℝ), ∃ ρ ≥ (0:ℝ),
      ∀ᶠ i in l, Priced (P i) (W i) (k i) (δ i) m g K b ε B C M c ρ F := by
  obtain ⟨M₀,_,C₀,hC₀,hrg⟩ := hreg
  have hT : ∀ᶠ i in l, Meet.Restart.Tight (W i) := hb.mono fun _ h =>
    h.fixed.actual.inside.tight h.fixed.actual.narrow.le
  have hδ : ∀ᶠ i in l, 0 ≤ δ i ∧ δ i ≤ 1 := hs.mono fun _ h =>
    ⟨h.1.le,by linarith only [hp,hσ,h.2.1]⟩
  obtain ⟨B₀,hB₀,hsub⟩ := Product.priced m g M₀ hC₀ (hb.mono fun _ h => h.conformal)
    (hb.mono fun _ h => h.fixed.actual.draw) hr (hG.mono fun _ h => Passage.field_moments h)
    hT hδ hm ht hη h₀ h₁ hD₀ hsp
  obtain ⟨B,hB,C,hC,M,hM,c,hc,ρ,hρ,hf⟩ := hrg B₀ hB₀
  refine ⟨B,hB,C,hC,M,hM,c,hc,ρ,hρ,?_⟩
  filter_upwards [hG,hb,hm,hd,hs,hT,hsub] with i hg hb hm hd hs ht' hsub
  have hu := hb.fixed.actual
  have hv := hb.fixed.equivariant
  rw [he] at hv
  exact hf hd.1 hg hd.2.1 hd.2.2 hm ht' hs.1 hs.2.1
    (hs.2.2.weaken ha (W i) z hu.narrow hu.inside hv hb.fixed.near) hsub

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
