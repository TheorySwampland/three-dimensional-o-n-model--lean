module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Jet

/-! Compare marked diagrams at their current prices. The price is
kept inside the point test so no ordering of the nodes is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}
    {n k : ℕ}

def Match (g : Group3) (x : Token F u r X) (y : Token F u r Y) :=
  (tag x).image (site g.1) = tag y ∧
  (nodes (chart x).val).image (item g) = nodes (chart y).val

def Dual (a : Wide) (g : Group3) (f : Table.Map (Token F u r X)) (h : Table.Map (Token F u r Y)) :=
  ∀ x y, Match g x y →
    Slot.price F a.val (chart x).val * f x =
      polarity g.2 (chart x).val * (Slot.price F a.val (chart y).val * h y)

def Related (a : Wide) (g : Group3) (μ : N (Token F u r X)) (ν : N (Token F u r Y)) :=
  ∀ f h, Dual a g f h → N.eval _ μ f = N.eval _ ν h

def Rotates (g : Group3) (D : Insertion F u r X η θ B) (E : Insertion F u r Y η θ B) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val →
    ∀ i x y, Match g x y →
      Related a g (Slot.price F a.val (chart x).val • D.run a i x)
        ((polarity g.2 (chart x).val * Slot.price F a.val (chart y).val) • E.run a i y)

variable {μ μ' : N (Token F u r X)} {ν ν' : N (Token F u r Y)}

theorem related_zero : Related a g (0 : N (Token F u r X)) (0 : N (Token F u r Y)) := by
  intro f h _
  rw [map_zero,map_zero,_root_.zero_apply,_root_.zero_apply]

theorem Related.add (h : Related a g μ ν) (h' : Related a g μ' ν') :
    Related a g (μ+μ') (ν+ν') := by
  intro f v hv
  rw [map_add,map_add,_root_.add_apply,_root_.add_apply,h _ _ hv,h' _ _ hv]

theorem Related.smul (h : Related a g μ ν) (c : ℝ) :
    Related a g (c • μ) (c • ν) := by
  intro f v hv
  rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,h _ _ hv]

theorem related_sum {I : Type*} {s : Finset I} {p : I → N (Token F u r X)}
    {q : I → N (Token F u r Y)} (h : ∀ i ∈ s, Related a g (p i) (q i)) :
    Related a g (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro f v hv
  rw [map_sum,map_sum,_root_.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i hi => h i hi _ _ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
