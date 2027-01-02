module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Barrier

/-! Every sufficiently late field gives all words on its own letter law. The constants and the starting depth are common to the entire family. -/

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
open Chain.Scale.Report.Gain.Trace (Shielded)
open Joining.Passage (Annular Parameters)
open Joining.Passage.Cover (Canonical)
open Joining.History (Stage)
open Carrier.Tier (Route)
open UniqueCFT.Report (Law)

variable {A κ I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m g : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {F : Frame κ} {b : Book κ} {l : Filter I}
    {P : I → FieldLaw 2} {δ : I → ℝ} {H : I → Reference.Source}
    {q : I → Letters (A × Tag.Bits)} {k : I → Critical.Interaction.Kernel 2}
    {A₀ : Seminorm ℝ (SpinTest 2)} {Q : FieldLaw 2} {D : ℝ}
    {U : Reader (A × Tag.Bits)} {W : I → Reader (A × Tag.Bits)}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {α : Group3 →* Equiv.Perm A}
    {z u h τ ε : ℝ}
    {r₁ : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {d B C L c ρ e E v b₀ : ℝ}

def Recovered (l : Filter I) (g : ℕ) (K : Channel (width m) (A × Tag.Bits))
    (q : I → Letters (A × Tag.Bits)) (d : ℝ) (k : I → Critical.Interaction.Kernel 2)
    (δ : I → ℝ) (b : Book κ) (ε : ℝ) (F : Frame κ) : Prop :=
  ∃ C ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∃ L ≥ (0:ℝ), ∃ c > (0:ℝ),
    ∀ᶠ i in l, ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      ∀ w, Geometry.Ready ε t j w →
        let T := Survey.panel K (shell m g (thickness 4 j)) (fun a x => d * Tag.mark a x)
          (marks b t j w)
        T.Positive (mean (q i) T.sites) ∧
          T.Priced (mean (q i) T.sites) (stationaryPoint (k i) (δ i) b t w) j B L c
            (Real.exp (B*F.size t))

set_option maxHeartbeats 1300000 in
theorem recovered (hm : 1 ≤ m) (hper : F.period = (width m:ℝ))
    (hK : Meet.Mixing.Interior K) (hr : r₁.kernel = Meet.Terminal.rule hK 0)
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 0 ≤ L) (hc : 0 < c) (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hv : 0 < v) (hb : 0 ≤ b₀) (he' : 0 < e) (hE : 0 ≤ E)
    (hs : ∀ᶠ i in l, Shielded r₁ (q i) e E ∧ Annular (q i) v b₀)
    (hG : ∀ᶠ i in l, Reference.Generates (H i) (P i))
    (hf : ∀ᶠ i in l, Bundle (P i) (δ i) K (q i) β U (W i) z u h τ)
    (hR : ∀ᶠ i in l, Restores (P i) (fun n => fine (δ i) n (W i)))
    (hM : ∀ᶠ i in l, Product.Markov (P i))
    (ha : ∀ᶠ i in l, Priced (P i) (W i) (k i) (δ i) m g K b ε B C L c ρ F) :
    Recovered l g K q d k δ b ε F := by
  obtain ⟨C',hC',hu⟩ := Price.uniform hm hper hK hr hτ he hg hε hB hC hL hc hρ hd hv hb he' hE
  refine ⟨C',hC',B,hB,L,hL,c/2,half_pos hc,?_⟩
  filter_upwards [hs,hG,hf,hR,hM,ha] with i hs hG hf hr hM ha
  exact hu hf.conformal hf.fixed.actual hr (Passage.field_moments hG) hf.base.homogeneous
    hf.base.fixed hf.base.strict hs.1 hs.2 hM ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
