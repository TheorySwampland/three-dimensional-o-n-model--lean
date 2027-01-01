module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Restrict

/-! Moving ordinary slots have a common growth and transfer rate before the terminal depth multiplier is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

variable {w : ι → Line A X} {g : ι → ℝ}

set_option maxHeartbeats 850000 in
theorem terminal (ha : PositiveScale l a) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in l, (w i).Valid U)
    (hl : ∀ᶠ i in l, ((w i).panel.legs.card:ℝ) ≤ L * window a i)
    (hz : ∀ᶠ i in l, (w i).panel.Restores (w i).output (w i).target (depth a D i) B C c)
    (hZ : ∀ᶠ i in l, (w i).panel.Restores ((w i).input U) (w i).source (depth a D i) B C c)
    (hi : ∀ j d : ℕ, ∀ᶠ i in l, ∀ h : (w i).Valid U,
      ((w i).table U h).Individual (√(a i))⁻¹ j d (√(a i))⁻¹)
    (hγ : 0 ≤ γ) (hg : ∀ᶠ i in l, 0 ≤ g i ∧ 1 + g i ≤ exp (γ*depth a D i))
    (he : ∀ r : ℕ, ∀ᶠ k in atTop, ∀ᶠ i in l, ∀ h : (w i).Valid U,
      ((w i).table U h).Raw k (g i) (a i ^ r)) :
    Meet.Graph.Growth l a (fun i => (w i).slot U B) ∧
    Meet.Graph.Transfer l a (fun i => (w i).slot U B) (L*log (2*B*(1+C))) c D := by
  let τ := {i // (w i).Valid U}
  let s : τ → ι := Subtype.val
  have hs : Tendsto s (comap s l) l := tendsto_comap
  have ha' : PositiveScale (comap s l) (a ∘ s) := ⟨hs.eventually ha.pos,ha.zero.comp hs⟩
  have hw := Panel.terminal
    (fun i : τ => (w (s i)).panel) U (fun i => (w (s i)).time)
    (fun i => (w (s i)).layer) (fun i => (w (s i)).law) (fun i => (w (s i)).shift)
    (fun i => i.property.1) (fun i => i.property.2) (D := D) (L := L) (c := c)
    (z := fun i => (w (s i)).target) (Z := fun i => (w (s i)).source) (F := g ∘ s)
    ha' hB hC (hs.eventually hl) (hs.eventually hz) (hs.eventually hZ)
    (fun j d => (hs.eventually (hi j d)).mono fun i h => h i.property)
    hγ (hs.eventually hg)
    (fun r => (he r).mono fun k h => (hs.eventually h).mono fun i h' => h' i.property)
  exact lift hp ha ⟨_,_,L,B,C,hw,le_rfl,Eventually.of_forall
    fun i => (w _).verified U i.property B⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
