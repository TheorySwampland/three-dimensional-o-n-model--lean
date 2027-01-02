module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both the support and the magnitude of the centered charge stay local. Its total mass factor uses the same fourth-moment bound as the change of charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement

open Finset WordJet TreeJet
open Chain.Scale.Report.Gain.Carrier.Balance (atSite crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {k : ℕ}


theorem centered_guard {S : Finset Site} {z : Site} {V : Finset Site}
    (hz : StatisticalMechanics.move z V ⊆ S) {Q : Model (↥S → A)} {B : ℝ}
    (hB : 0 ≤ B) (hq : Q.price (Kernel.reveal id) k 4 ≤ B^4)
    (f : (↥V → A) → Direction) (H : ℝ) (hH : 0 ≤ H) (hf : ∀ o, testNorm k 1 (f o) ≤ H) :
    Guard k 1 ↑(StatisticalMechanics.move z V) (Relay.center Q (f ∘ crop hz)) (2*B*H) := by
  refine ⟨by positivity,?_,center_bound hB hq hH (fun _ => hf _)⟩
  intro x y h
  have he : crop hz x = crop hz y :=
    funext fun i => h (atSite hz i) ((StatisticalMechanics.mem_move z i.val).mpr i.property)
  simp only [Relay.center,Function.comp_apply,he]

theorem size {m j b : ℕ} (z : Site) (hb : TreeJet.Layout.budget m 1 ≤ b)
    (hj : 25 * width m ≤ j) :
    j*Entry.cost 1 j + (StatisticalMechanics.move z (box (j^2))).card ≤ j^b := by
  have hp : 3 ≤ j := by
    have := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
    omega
  have hu : 2*j^2+1 ≤ j^3 := by
    have hl := Nat.mul_le_mul_right (j^2) hp
    have hg : 1 ≤ j^2 := one_le_pow₀ (by omega)
    rw [pow_succ j 2,mul_comm (j^2) j]
    omega
  refine le_trans (Nat.add_le_add le_rfl ?_) (Entry.paired hb hj)
  rw [StatisticalMechanics.move,card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  refine (Nat.pow_le_pow_left hu 3).trans
    (le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega : 0 < j)))
  rw [← pow_mul,Entry.cost]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Replacement
end
