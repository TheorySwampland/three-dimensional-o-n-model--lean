module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reveal
import Mathlib.Tactic.Linarith

/-! The centered insertion is read on the translate of the original
square-radius box. Its deterministic reveal fits into the very first
passage and into a joint reading with each outer template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference TreeJet Finset
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open TreeJet.Layout (budget)
open scoped Classical

def initial (p : Site) (j : ℕ) := StatisticalMechanics.move p (box (j^2))

namespace Placed

variable {A I : Type} [Fintype A] [Fintype I] {m N j d B k L n : ℕ} {p : Site}
    {K : Channel (width m) A} (h : Placed m N j d p) (hd : 8*j^2 ≤ d)
    {Q : Model (↥(domain m j) → A)} {r δ η : ℝ}

include h in
theorem initial_card : (initial p j).card ≤ j*Entry.cost N j := by
  have hj : 3 ≤ j := by have := h.large; have := Block.width_pos m; omega
  have hN := h.exponent
  have hu : 2*j^2+1 ≤ j^3 := by
    have hl := Nat.mul_le_mul_right (j^2) hj
    have hp : 1 ≤ j^2 := one_le_pow₀ h.positive
    rw [show (3:ℕ) = 2+1 from rfl,pow_succ j 2,mul_comm (j^2) j]
    omega
  rw [initial,StatisticalMechanics.move,card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  refine (Nat.pow_le_pow_left hu 3).trans (le_trans ?_ (Nat.le_mul_of_pos_left _ h.positive))
  rw [← pow_mul,Entry.cost]
  exact Nat.pow_le_pow_right h.positive (by omega)

include h hd in
theorem initial_inside : initial p j ⊆ TreeJet.Layout.inner m (j^N) d p := by
  intro x hx
  refine h.room.within (((Block.mem_move_box _ _ _).mp hx).trans ?_)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
  exact_mod_cast hd

def first (A : Type) [Fintype A] :
    Kernel (↥(domain m j) → A) (↥(initial p j) → A) :=
  read A (h.fits (h.initial_inside hd))

theorem first_housed (P : Recovery.Letter.Sensor A 0 L) (hr : 3*(width L*d) ≤ 4*n) :
    (h.first hd A).Housed P (center 0 L p) n :=
  h.read_housed (h.initial_inside hd) P hr

variable [Nonempty A]

theorem first_passage (hc : Meet.Mixing.Interior K)
    (hB : budget m N ≤ B) (hq : Transferable K B j k r δ η Q) :
    Passage Q k r δ η ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc) (h.first hd A) :=
  h.reveal hc (h.initial_inside hd) hB hq h.initial_card

theorem first_join {U : Set Site} {P : Kernel (↥(domain m j) → A) I}
    (hB : budget m N ≤ B) (v : Entry.Bundle K j (j*Entry.cost N j) U P) :
    Survey.Sensed K (j^B) j (P.join (h.first hd A)).prob :=
  v.sensed.attach (h.fits (h.initial_inside hd))
    (Kernel.reveal (id : (↥(initial p j) → A) → _)).privateLaw
    ((Nat.add_le_add le_rfl h.initial_card).trans (Entry.paired hB h.large))

end Placed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
