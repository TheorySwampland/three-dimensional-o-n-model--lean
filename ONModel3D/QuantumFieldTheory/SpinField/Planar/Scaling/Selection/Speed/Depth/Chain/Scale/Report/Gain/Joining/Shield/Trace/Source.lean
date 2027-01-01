module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Atoms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Counter

/-! Extract the zero-degree row and the two support bounds before any inverse transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Activation.Record (atoms Equivalent direction termPrice)
open Translation (Tilt)

variable {W : Type} [MeasurableSpace W] {A : Type} [MeasurableSpace A] [Fintype A]
    {Z : Tilt A} {f : (↥Z.zone → A) → ℝ}
    {ξ : Finset Site → (↥Z.zone → A) → N W} {X Y : Finset Site}
    {whereAt : W → Finset Site} {t K δ : ℝ}

theorem atoms_zero (Z : Tilt A) (f : (↥Z.zone → A) → ℝ)
    (ξ : Finset Site → (↥Z.zone → A) → N W) (X : Finset Site) (t : ℝ) :
    atoms Z f X ξ t 0 = ∑ x, f x • ξ ∅ x := by
  simp [atoms,termPrice]

theorem atoms_empty (Z : Tilt A) (f : (↥Z.zone → A) → ℝ)
    (ξ : Finset Site → (↥Z.zone → A) → N W) (t : ℝ) (n : ℕ) :
    atoms Z f ∅ ξ t (n+1) = 0 := by
  have he : (∅ : Finset Site).powersetCard (n+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro S hs
    obtain ⟨hs,h⟩ := mem_powersetCard.mp hs
    simp [subset_empty.mp hs] at h
  rw [atoms,he,sum_empty]

theorem site_grade
    (hξ : ∀ S ⊆ X, ∀ x, ∀ g : Table.Map W, (∀ w, whereAt w = S → g w = 0) →
      N.eval _ (ξ S x) g = 0) (l : ℕ) :
    atoms Z f X ξ t l ∈ grade (fun w => (whereAt w).card) l :=
  by
    simpa only [Nat.zero_add] using Record.atoms_mem (t := t) (U := X) Z f ξ
      (fun w => (whereAt w).card) (b := 0) (fun S hS x g hg =>
        hξ S hS x g fun w hw => hg w (by simp only [hw,Nat.zero_add,le_refl])) l

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
