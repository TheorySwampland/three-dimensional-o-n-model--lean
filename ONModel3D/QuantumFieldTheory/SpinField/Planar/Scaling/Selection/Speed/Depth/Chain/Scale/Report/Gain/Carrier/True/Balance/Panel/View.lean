module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Endpoint

/-! The restricted prefix on a translated cell panel. Only reports in the central box enter this observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}

variable {b c : Site → X → A} {hw : StatisticalMechanics.move z (box n) ⊆ box N}

def subchart (b : Site → X → A) (m : ℕ) (x : Word X n)
    (i : {j : ↥(box n) // j.val ∈ box m}) := b i.val.val (x i.val)

def ViewMatch (b c : Site → X → A) (z : Site) (n : ℕ) : Prop :=
  ∀ v ∈ box n, b (z+v) = c v

theorem ViewMatch.sees (h : ViewMatch b c z n)
    (hw : StatisticalMechanics.move z (box n) ⊆ box N) (m : ℕ) :
    Sees (chart b) (subchart c m ∘ crop hw) := by
  intro x y e
  funext i
  have he := congrFun e (atSite hw i.val)
  change b (z+i.val.val) (x (atSite hw i.val)) = b (z+i.val.val) (y (atSite hw i.val)) at he
  rw [h _ i.val.property] at he
  exact he

theorem ViewMatch.covers (h : ViewMatch b c z n)
    (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hz : z ∈ box a) (hm : a+l ≤ m) (hn : m ≤ n) (hl : box l ⊆ box N) :
    Sees (subchart c m ∘ crop hw) (localChart b hl) := by
  intro x y e
  funext i
  have hv := add_inside (neg_inside hz) i.property hm
  let j : ↥(box n) := ⟨-z+i.val,box_subset hn hv⟩
  have hj : atSite hw j = ⟨i.val,hl i.property⟩ := Subtype.ext (add_neg_cancel_left z i.val)
  have he := congrFun e ⟨j,hv⟩
  change c j.val (x (atSite hw j)) = c j.val (y (atSite hw j)) at he
  rw [← h _ j.property,hj,show z+j.val = i.val from add_neg_cancel_left _ _] at he
  exact he

theorem subchart_reads [Fintype X] (q : Law (Word X n)) (b : Site → X → A) (m d : ℕ)
    (F G : Word X n → ℝ) :
    ReadsOn (fun i : ↥(box n) => i.val ∈ box m)
      (Fibre.response q (subchart b m) d F G) := by
  intro x y e
  exact response_sees q _ d F G (funext fun i => congrArg (b i.val.val) (e i.val i.property))

theorem ViewMatch.branch {F C : Type} (a : X → F) (b : X → C) {S T : Finset Site}
    (h : ∀ v ∈ box n, z+v ∈ S ↔ v ∈ T) :
    ViewMatch (Balance.branch a b S) (Balance.branch a b T) z n := by
  intro v hv
  funext x
  simp only [Balance.branch,h v hv]

theorem ViewMatch.uniform (b : X → A) (z : Site) (n : ℕ) :
    ViewMatch (fun _ => b) (fun _ => b) z n :=
  fun _ _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
