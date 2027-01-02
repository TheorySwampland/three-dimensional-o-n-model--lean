module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Restrict

/-! Restrict to valid panels for the moving witness and descend all four eventual assertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Meet.Graph (Growth Transfer)
open Restore.SiteData.Price (program Paid paid frozen)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ} {w : ι → Line A X} {g : ι → ℝ}

set_option maxHeartbeats 850000 in
theorem priced_terminal (ha : PositiveScale l a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hp : ∀ᶠ i in l, (w i).Valid U)
    (hl : ∀ᶠ i in l, ((w i).panel.legs.card:ℝ) ≤ L * window a i)
    (hm : ∀ᶠ i in l, ∑ o ∈ (w i).panel.atoms, (w i).output ((w i).panel.joint o) ≤ 1)
    (hz : ∀ᶠ i in l, (w i).panel.Priced (w i).output (w i).target (depth a D i) B C c
      (exp (H * window a i)))
    (hZ : ∀ᶠ i in l, (w i).panel.Restores ((w i).input U) (w i).source (depth a D i) B C c)
    (hi : ∀ j d : ℕ, ∀ᶠ i in l, ∀ h : (w i).Valid U,
      ((w i).table U h).Individual (√(a i))⁻¹ j d (√(a i))⁻¹)
    (hγ : 0 ≤ γ) (hg : ∀ᶠ i in l, 0 ≤ g i ∧ 1 + g i ≤ exp (γ*depth a D i))
    (he : ∀ r : ℕ, ∀ᶠ k in atTop, ∀ᶠ i in l, ∀ h : (w i).Valid U,
      ((w i).table U h).Raw k (g i) (a i ^ r)) :
    Growth l a (fun i => (w i).slot U B) ∧
    Transfer l a (fun i => (w i).slot U B) (L*log (2*B*(1+C))) c D := by
  let τ := {i // (w i).Valid U}
  let s : τ → ι := Subtype.val
  have hs : Tendsto s (comap s l) l := tendsto_comap
  have ha' : PositiveScale (comap s l) (a ∘ s) := ⟨hs.eventually ha.pos,ha.zero.comp hs⟩
  obtain ⟨hu,ht⟩ := priced_lines (U := U) (w := w ∘ s) (g := g ∘ s) (D := D)
    (L := L) (c := c) ha' hB hC hH (fun i => i.property)
    (hs.eventually hl) (hs.eventually hm) (hs.eventually hz) (hs.eventually hZ)
    (fun j d => (hs.eventually (hi j d)).mono fun i h => h i.property)
    hγ (hs.eventually hg)
    (fun r => (he r).mono fun k h => (hs.eventually h).mono fun i h' => h' i.property)
  refine ⟨⟨descend hp hu.zero,?_⟩,⟨⟨fun m => descend hp (ht.control.bounded m),?_⟩,
    descend hp ht.stationary⟩⟩
  · intro j
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => descend hp ?_
    exact (hu.positive j).bound hε
  intro r
  filter_upwards [ht.control.accuracy r] with m hm
  exact descend hp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
