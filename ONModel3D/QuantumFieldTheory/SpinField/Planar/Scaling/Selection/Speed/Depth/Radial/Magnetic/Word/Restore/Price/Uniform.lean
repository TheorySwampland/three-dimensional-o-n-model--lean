module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Recover

/-! Choose the geometric, annular and rate thresholds together before selecting any of the moving laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded Fixed)
open Joining.Passage (Annular)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Letter.Packet.Field (Realizes)
open Carrier.Tier (Route)
open Meet.Mixing (mean)
open Real

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}
    {r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {e D v b₀ a : ℝ} {p : Letters (A × Tag.Bits)}

set_option maxHeartbeats 1700000 in
theorem uniform (hm : 1 ≤ m) (hp : F.period = (width m:ℝ)) (hK : Meet.Mixing.Interior K)
    (hr : r.kernel = Meet.Terminal.rule hK 0)
    (hτ : b.unit.val ≤ 1) (he : 0 ≤ ε) (hg : 0 < g) (hε : 16 ≤ (g:ℝ)*ε)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hL : 0 ≤ L) (hc : 0 < c) (hρ : 0 ≤ ρ) (hd : 0 < d)
    (hv : 0 < v) (hb : 0 ≤ b₀) (he' : 0 < e) (hD : 0 ≤ D) :
    ∃ C' ≥ (1:ℝ),
      ∀ {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {p : Letters (A × Tag.Bits)}
        {k : Critical.Interaction.Kernel 2} {δ a : ℝ},
        Stress.ConformalLaw μ δ → Realizes μ δ K p W a →
        Restores μ (fun n => fine δ n W) → Moments μ → Homogeneous p → K.push p = p →
        Strict p → Shielded r p e D → Annular p v b₀ → Product.Markov μ →
        Priced μ W k δ m g K b ε B C L c ρ F →
        ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C' (F.size t), ∀ w, Geometry.Ready ε t j w →
          let T := Survey.panel K (shell m g (thickness 4 j)) (fun i x => d * Tag.mark i x)
            (marks b t j w)
          let P := mean p T.sites
          T.Positive P ∧ T.Priced P (stationaryPoint k δ b t w) j B L (c/2) (exp (B*F.size t)) := by
  have hC₁ := hC.trans (le_max_left C (B/(c/2)))
  obtain ⟨C',hC',ha⟩ := height ((paid ρ (c/2)).and (wall hm hK hr hv hb he' hD))
    hC₁ hp hK hτ he hg hε
  refine ⟨C',hC₁.trans hC',?_⟩
  intro μ W p k δ a hμ hu hs hM hh hp' hz hbar han hsep hcal t j hj w hw
  obtain ⟨⟨hcost,hwall⟩,hparcel⟩ := ha t j hj
  obtain ⟨_,hfix⟩ := fixed hK hr hh hp' hbar
  have ht := hu.inside.tight hu.narrow.le
  have hwidth : 1 < width m := by unfold width; omega
  have hd' := (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hC')).trans hj
  have he₀ := reserve (F.size_nonneg t) hc hL (hC₁.trans hC') ((le_max_right ..).trans hC') hj
  have h := recover hcal hB hL hc hρ hK ht hwidth hg hd hsep t hd' w hw
    (hparcel w hw) hcost he₀ (fun hN => hwall hN hμ hu hs hM hz hfix han)
  rwa [hu.draw] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
