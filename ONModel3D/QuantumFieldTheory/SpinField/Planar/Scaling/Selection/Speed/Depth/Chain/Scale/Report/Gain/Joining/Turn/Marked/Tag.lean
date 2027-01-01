module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Operation

/-! A letter assignment can have background graphs outside the set of selected columns. Compare its full graph and the selected tags separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked


open Finset
open scoped Classical
open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)
open Precision.Seed (Bare Mark)
open Precision.Seed.Bare (track)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}
    {n k : ℕ}

def Match (g : Group3) (x : Mark F u r X) (y : Mark F u r Y) :=
  x.1.image (site g.1) = y.1 ∧ (nodes x.2.val).image (item g) = nodes y.2.val

def Dual (a : Wide) (g : Group3) (f : Table.Map (Mark F u r X)) (h : Table.Map (Mark F u r Y)) :=
  ∀ x y, Match g x y →
    Slot.price F a.val x.2.val * f x =
      polarity g.2 x.2.val * (Slot.price F a.val y.2.val * h y)

def Related (a : Wide) (g : Group3) (μ : N (Mark F u r X)) (ν : N (Mark F u r Y)) :=
  ∀ f h, Dual a g f h → N.eval _ μ f = N.eval _ ν h

variable {μ μ' : N (Mark F u r X)} {ν ν' : N (Mark F u r Y)}

theorem related_zero : Related a g (0 : N (Mark F u r X)) (0 : N (Mark F u r Y)) := by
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

theorem related_sum {I : Type*} {s : Finset I} {p : I → N (Mark F u r X)}
    {q : I → N (Mark F u r Y)} (h : ∀ i ∈ s, Related a g (p i) (q i)) :
    Related a g (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro f v hv
  rw [map_sum,map_sum,_root_.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i hi => h i hi _ _ hv

theorem transfer (e : X.image (site g.1) = Y) {x : Mark F u r X} {y : Mark F u r Y}
    (h : Match g x y) {p : Site × Fiber F u r X} {q : Site × Fiber F u r Y}
    (he : site g.1 p.1 = q.1) (hn : (nodes p.2.val).image (item g) = nodes q.2.val) :
    Match g (track x.1 p) (track y.1 q) := by
  refine ⟨?_,hn⟩
  have hm : q.1 ∈ Y ↔ p.1 ∈ X := by
    rw [← he,← e]
    refine ⟨fun hi => ?_,fun hi => mem_image_of_mem _ hi⟩
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hi
    exact (site g.1).injective hz' ▸ hz
  simp only [track,hm]
  split
  · rw [image_insert,h.1,he]
  exact h.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Marked
end
