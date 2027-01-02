module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Line

/-! Apply the paid comparison to each line of true terminal records with the same underlying expansion. -/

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
theorem priced_lines (ha : PositiveScale l a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hp : ∀ i, (w i).Valid U)
    (hl : ∀ᶠ i in l, ((w i).panel.legs.card:ℝ) ≤ L * window a i)
    (hm : ∀ᶠ i in l, ∑ o ∈ (w i).panel.atoms, (w i).output ((w i).panel.joint o) ≤ 1)
    (hz : ∀ᶠ i in l, (w i).panel.Priced (w i).output (w i).target (depth a D i) B C c
      (exp (H * window a i)))
    (hZ : ∀ᶠ i in l, (w i).panel.Restores ((w i).input U) (w i).source (depth a D i) B C c)
    (hi : ∀ j d : ℕ, ∀ᶠ i in l, ((w i).table U (hp i)).Individual (√(a i))⁻¹ j d (√(a i))⁻¹)
    (hγ : 0 ≤ γ) (hg : ∀ᶠ i in l, 0 ≤ g i ∧ 1 + g i ≤ exp (γ*depth a D i))
    (he : ∀ r : ℕ, ∀ᶠ k in atTop, ∀ᶠ i in l, ((w i).table U (hp i)).Raw k (g i) (a i ^ r)) :
    Growth l a (fun i => (w i).slot U B) ∧
    Transfer l a (fun i => (w i).slot U B) (L*log (2*B*(1+C))) c D := by
  let t := fun i => (w i).table U (hp i)
  have hq : ∀ᶠ i in l, (t i).actual.Second (2*B) := by
    filter_upwards [hZ] with i h
    exact frozen _ _ _ (Profile.test_graded U (w i).time (w i).layer)
      (hp i).1 (hp i).2 (w i).shift hB h
  have hv : ∀ᶠ i in l, Paid (t i) (w i).target (depth a D i) B C c (H*window a i) := by
    filter_upwards [hm,hz] with i hi hz
    exact paid _ _ _ (Profile.test_graded U (w i).time (w i).layer)
      (hp i).1 (hp i).2 (w i).shift hi hz
  have hw := program (t := t) ha hB hC hH hl hq hv hi hγ hg he
  exact hw.slots ha fun i => (w i).verified U (hp i) B

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
