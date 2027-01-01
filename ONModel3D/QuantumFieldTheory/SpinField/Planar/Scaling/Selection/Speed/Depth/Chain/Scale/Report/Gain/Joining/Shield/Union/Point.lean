module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed
/-! The operation on an unlabelled token is a special case of the operation on labelled graphs. Evaluate it on actual graph masses before adjoining a second component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

open Acceleration.Start (Insertion Token chart tag measurable_chart)

def tokens {u r : ℝ} (I : Insertion F u r X η θ B) : Record F (Token F u r X) η θ B X where
  graph w := (chart w).val
  measured := measurable_subtypeVal.comp measurable_chart
  used w := (tag w).card
  run := I.run
  one := I.one
  room := I.room
  test := I.test
  support := I.support
  cost := I.cost

theorem tokens_operation {u r : ℝ} (I : Insertion F u r X η θ B) (n : ℕ) :
    (tokens I).operation n = I.operation n := rfl

variable (D)

def atom (a : Wide) (x : W) : N W := price F a.val (D.graph x) • N.dirac x

def level (n k : ℕ) := Acceleration.Start.width D.room (max n X.card) k

theorem level_step (hk : k < n) :
    (D.level n (k+1)).val = (D.level n k).val - (θ.val-η.val)/(max n X.card:ℕ) :=
  width_step _ (hk.trans_le (le_max_left ..))

theorem relax_atom (hk : k < n) (x : W) :
    (D.operation n).relax k (D.atom (D.level n k) x) = D.atom (D.level n (k+1)) x := by
  change D.pass _ _ = _
  rw [atom,map_smul,pass,N.push_dirac,smul_smul,price_damp,atom,level_step D hk,id_eq]

theorem insert_atom (hk : k < n) (i : ℕ) (x : W) :
    (D.operation n).insert k i (D.atom (D.level n k) x) =
      price F (D.level n (k+1)).val (D.graph x) • D.run (D.level n (k+1)) i x := by
  have hl : k < max n X.card := hk.trans_le (le_max_left ..)
  simp only [operation,dite_eq_left hl,atom,map_smul,Channel.push_dirac,channel,smul_smul,
    price_damp,level_step D hk]
  rfl

theorem tested_point {f g : N W → ℝ} (hf : Tested f) (hg : Tested g)
    (h : ∀ w, f (D.atom a w) = g (D.atom a w)) : f = g := by
  refine hf.ext hg fun w => ?_
  obtain ⟨T,hT⟩ := hf
  obtain ⟨S,hS⟩ := hg
  have he := h w
  simp only [atom,hT,hS,map_smul,_root_.smul_apply,smul_eq_mul] at he
  rw [hT,hS]
  exact mul_left_cancel₀ (price_pos F a.val (D.graph w)).ne' he

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
