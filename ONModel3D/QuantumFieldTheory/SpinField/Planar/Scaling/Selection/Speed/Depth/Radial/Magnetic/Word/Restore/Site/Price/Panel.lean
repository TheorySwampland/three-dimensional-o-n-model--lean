module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Fee

/-! Read the paid stationary table and the moving table on exactly the same panel and detector displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

open Profile (Panel base)

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (f : T.Test → X → Direction) (u : T.Test → ℝ)
    (hf : ∀ g, Arm.Graded (f g)) (hq : T.Positive (base ∘ f)) (hu : T.Positive u)
    (x : X) {J : ℕ} {v E : ℝ}

local notation "W" => T.ordinary f u hf hq hu

theorem paid (hp : ∑ o ∈ T.atoms, u (T.joint o) ≤ 1)
    (h : T.Priced u v J B K c (exp E)) :
    Paid ((W).table x) v J B K c E := by
  refine ⟨hp,?_,?_⟩
  · change ∑ o ∈ T.atoms, u (T.joint o) *
        (∏ i ∈ T.legs, (((W).table x).leg o i).F)^2 ≤ ((2*B)^T.legs.card * exp E)^2
    simp only [Panel.end_score]
    exact h.whole
  rw [Panel.end_total]
  exact h.total

theorem frozen (hB : 1 ≤ B) (h : T.Restores (base ∘ f) v J B K c) :
    ((W).table x).actual.Second (2*B) := by
  have hp := T.actual_restored f u hf hq hu x h
  exact hp.second hB (Table.actual_subword hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
