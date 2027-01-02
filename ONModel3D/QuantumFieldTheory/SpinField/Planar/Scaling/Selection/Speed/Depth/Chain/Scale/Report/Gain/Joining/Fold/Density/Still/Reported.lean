module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Report

/-! Attach the common clipped exterior report to the terminal panel. The other kernel is retained in the same ambient sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}
variable [NormedAddCommGroup X]
    {T : Profile.Panel A} {G : T.Test → X → Direction}
    {x : X} {E : Finset T.I} {n : ℕ} {H M : ℝ}

variable {κ : Type} [Fintype κ]
    {P : Relay.Panel (↥S → A)} {d : Relay.Fee κ}
    {V : Relay.System (↥S → A) κ}

attribute [local instance] Relay.Panel.finite

theorem reported (h : Survey.sites K Y w ⊆ S)
    (hl : ∀ i : Survey.Index w,
      (↑(inputs K (Y (w.get i)).2 (Y (w.get i)).1) : Set Site) ⊆ P.regionᶜ)
    (hB : 1 ≤ B) (hr : 0 ≤ d.r) (hu : d.r ≤ 1)
    (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (ha : V.law.Faithful ((channel h).join P.kernel) d.k d.r δ d.η)
    (hp : ∀ f, V.law.fare P.kernel d.k d.r f ≤ H*P.charge.mass d.k d.r f)
    (mark : Fin 2 → A → ℝ)
    (g : (Survey.panel K Y mark w).Test → X → Direction) (x : X)
    (E : Finset (Survey.Index w)) (ε : ℝ) (j : ℕ) :
    Relay.Rated V d P (report (channel h)
      (clipped (Survey.panel K Y mark w) g x E B ε d.k j))
      d.k ((1+δ)*(charge B ε j E.card*H)) (charge B ε j E.card) :=
  Relay.Rated.reported (located h hl) (charge_nonneg hB ε j _) hH
    (clipped_le hB hr hu _ g x E ε _ j) ha hd hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
