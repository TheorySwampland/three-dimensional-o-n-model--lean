module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Clear

/-! The number of replacements on the intermediate shell is fixed
before the physical widths of the seams are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

def count : ℕ := Fintype.card Line + Fintype.card Tip

theorem erase (hp : Paid n Z C) (he : 0 < ε)
    (hv : (m+1)*(2*v)+1 ≤ n) (hw : 4*w ≤ v)
    (ht : TipCost m v ε) (hl : LineCost n w v ε)
    (hE : ∀ x ∈ surface n, Clear n w x → x ∈ E) :
    Deletions Z C ε E count (surface n : Set Site) := by
  have hn : 2*v < n := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hv
  refine cascade (n := Fintype.card Tip) (Strip n w v) (Stays n w) he
    (fun _ hd => line_step hp hn hw hl hd) Finset.univ
    ⟨Finset.Subset.refl _,fun _ hx _ => hx⟩ ?_
  intro D hd hno
  let stable := fun S : Finset Site => S ⊆ surface n ∧ ∀ p : Line, ∀ x ∈ S, ¬ Strip n w v p x
  have hs : stable D := ⟨hd.1,fun p => hno p (Finset.mem_univ _)⟩
  have h₁ : ∀ S, stable S → ∀ i, ∃ Q : Finset Site,
      Erasable Z C ε S Q ∧ stable (S \ Q) ∧ ∀ x ∈ S \ Q, ¬ End n v i x := by
    intro S hS i
    obtain ⟨Q,hq,hq',hu⟩ := tip_step hp hv ht hS.1 i
    exact ⟨Q,hq,⟨hq',fun p x hx => hS.2 p x (Finset.mem_sdiff.mp hx).1⟩,hu⟩
  rw [← Nat.add_zero (Fintype.card Tip)]
  refine cascade (n := 0) (End n v) stable he h₁ Finset.univ hs ?_
  intro S hS hm
  refine .done fun x hx => hE x (hS.1 hx) ?_
  exact clear_after hw (by omega) (hS.1 hx) (fun p => hS.2 p x hx)
    (fun i => hm i (Finset.mem_univ _) x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
