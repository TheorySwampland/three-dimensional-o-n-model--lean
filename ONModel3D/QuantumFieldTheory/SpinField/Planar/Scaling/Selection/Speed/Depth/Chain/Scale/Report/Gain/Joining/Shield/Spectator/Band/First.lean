module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Paid

/-! At the first actual insertion no higher coefficients occur. The sole explicit derivative is that of the untouched word at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow MeasureTheory Filter
open Network.Flow.Room (Ample)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Support (Space Fiber Carrier)
open Precision.Seed (Bare)
open scoped Classical Topology NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {η θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e Z hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (hχ : θ.val < χ.val)
    (hu : r/2 ≤ u) (hv : 0 ≤ v) (hg : u+v < r) {P Q : ℝ}
    {i : Site} {U : ℝ → Space G v r {i}} {ρ : ℝ≥0}

open Acceleration.Start.Local (site region)
variable {X : Finset Site} {a : Wide} {E : Set (Flow.Family × Network.Volume.Space)}

variable {V Y : Finset Site} {Z₀ : ∀ i : ↥V, ℝ → Space G v r {i.val}}
    (gU : ∀ i, Motion P Q (Z₀ i))
    (hρ : ∀ i, (stepGerm A h hs hb hw hχ hu hv hg (gU i)).Room ρ)
    (hp : 0 < ρ)
    (hR : 1 ≤ rate G T b r u v d M m θ χ P Q)

theorem Germ.zero {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : ℝ → H}
    (g : Germ P x) : g.z 0 = x 0 := by
  have h : HasSum (fun j : ℕ => (0:ℝ)^j • g.z j) (g.z 0) := by
    simpa only [pow_zero,one_smul] using
      hasSum_single (f := fun j : ℕ => (0:ℝ)^j • g.z j) 0
        (fun j hj => by rw [zero_pow hj,zero_smul])
  exact h.unique g.sum.self_of_nhds

set_option maxHeartbeats 1500000 in
theorem first (S : Finset ↥V) (i : ↥V) (hi : i ∉ S) (ha : η.val ≤ a.val)
    (w : Fiber G u r X) (hx : i.val ∈ X) (hy : i.val ∉ Y)
    (hz : Carrier G u r Y w.val) (f : Table.Map (Site × Fiber G u r X)) :
    Slot.price G a.val w.val *
      N.eval _ ((issue (Cell.choose r V) (letters A h hs hb hw hχ hu hv hg gU hρ)
        hb hp hw hR S i).run a 0 w) f =
      N.eval _ (deriv (Z₀ i) 0) (cash hχ (passive_le hu hg) (front a θ w.val i.val f)) +
      N.eval _ (Z₀ i 0) (responseTest A h hs hb hw hχ hu hg a i.val w f 0) := by
  rw [paid A h hs hb hw hχ hu hv hg gU hρ hp hR S i hi ha 0 w hx hy hz f]
  simp [Germ.zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
