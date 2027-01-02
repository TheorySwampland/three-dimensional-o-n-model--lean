module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Reported

/-! Apply the terminal comparison with the omitted gates absent. Only the retained supports must avoid the terminal panel. -/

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
    (mark : Fin 2 → A → ℝ)
    (G : (Survey.panel K Y mark w).Test → X → Direction)
    (x : X) (E : Finset (Survey.Index w))

local notation "T" => Survey.panel K Y mark w

variable {κ : Type} [Fintype κ]
    {P : Relay.Panel (↥S → A)} {d : Relay.Fee κ}
    {V : Relay.System (↥S → A) κ} {H : ℝ}

attribute [local instance] Relay.Panel.finite

theorem accepted (h : Survey.sites K Y w ⊆ S)
    (hl : ∀ i ∈ E, (↑(inputs K (Y (w.get i)).2 (Y (w.get i)).1) : Set Site) ⊆ P.regionᶜ)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hd : 0 ≤ δ)
    (ha : V.law.Faithful ((selected h E).join P.kernel) d.k d.r δ d.η)
    (hp : ∀ f, V.law.fare P.kernel d.k d.r f ≤ H*P.charge.mass d.k d.r f)
    (hr : 0 ≤ d.r) (hu : d.r ≤ 1) (ε : ℝ) (j : ℕ) :
    Relay.Rated V d P (report (channel h) (clipped T G x E B ε d.k j))
      d.k ((1+δ)*(charge B ε j E.card*H)) (charge B ε j E.card) := by
  rw [clipped_selected]
  exact Relay.Rated.reported (selected_located h E hl) (charge_nonneg hB ε j _) hH
    (fun o => (TreeJet.norm_scale hr hu _ _).trans (Crop.cut_bound hB ε _ _ _ _)) ha hd hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
