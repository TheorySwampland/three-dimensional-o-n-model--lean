module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Reserved

/-! Keep the actual product law of the field sensors on precisely the
erased price cells. Empty erasure produces a constant test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {r : Experiment.Rows L B}
    {η : Pattern 2 L.region}
open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

open TreeLaw (fixedRows factor signals)
open Frontier.Letter.Physical.Window (touching touch_iff)

variable {k : ℕ} {Z : Finset Site} (P : Reference.Sensor (Field 2) B)
    (t : Balance.Track B ρ J b G)

def sites (L : Experiment.Layout m) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z) :=
  D.biUnion fun z => pixels L ((shadows hz).sites z)

theorem sites_eq (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z) :
    pixels L (D.biUnion (shadows hz).sites) = sites L hz D := by
  ext y
  simp only [sites,mem_biUnion,pixel_iff]
  constructor
  · rintro ⟨p,⟨z,hz,he⟩,rfl⟩
    exact ⟨z,hz,p,he,rfl⟩
  rintro ⟨z,hz,p,he,rfl⟩
  exact ⟨p,⟨z,hz,he⟩,rfl⟩

include t in
theorem magnetic (L : Experiment.Layout m) (hl : L.Separate)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
    {A : Finset (L.grow (k+1)).Index}
    (ha : A ⊆ earlier (L.grow (k+1)) k)
    (hn : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hd : (A : Set (L.grow (k+1)).Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below (L.grow (k+1)) i) (Frontier.Letter.Physical.below (L.grow (k+1)) j))
    (g : (↥A → B) → ℝ) (hg : ∀ z, g z ∈ Set.Icc 0 1) :
    Draws P (sites (L.grow (k+1)) hz (touching hz A)) 0 1
      (fun ω => (Law.array (signals P (L.grow (k+1)) ρ.kernel A ω)).mean g) := by
  rw [← sites_eq]
  refine observation P (t := t) (L.grow_separate hl _) ?_ ?_ hd g hg
  · intro i hi d
    obtain ⟨z,hz₀,hh⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨z,hz₀,(shadows hz).closed z i hh d⟩
  intro x hx
  obtain ⟨z,⟨hu,hx⟩,_⟩ := owns L hl hz ha hn hx
  exact mem_biUnion.mpr ⟨z,hu,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
