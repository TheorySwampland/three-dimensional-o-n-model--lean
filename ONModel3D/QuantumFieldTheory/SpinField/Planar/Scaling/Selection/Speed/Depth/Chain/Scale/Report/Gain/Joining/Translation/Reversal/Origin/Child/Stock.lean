module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed

/-! Freeze an arbitrary local insertion on the old sites of the first parent board. A single old assignment carries it and contributes exactly its norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child

open Network Network.Flow Finset
open Acceleration.Support (Space)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course Stock)
open Translation.Packet (packets grid seedRegister seed_current)
open Translation.Attach (starts)
open scoped Classical

variable {κ B : Type} [Fintype B] {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    {U V R X Y W : Finset Site} (C : Course F B m a u r H δ)

def held (pad : B) (χ : Space F u r Y) (w : Words B Y) :=
  if w = fun _ => pad then χ else 0

def entry (h : Y ⊆ C.area 0) (χ : Space F (r*(1/2+δ)) r Y) (X : Finset Site) :=
  Switch.required C.scheme C.length C.η h (held C.pad χ)
    (C.d 0) C.W (C.Q (C.area 0)) (fun _ => 1) X

def initial (L : Experiment.Layout m) (h : Y ⊆ C.area 0) (χ : Space F (r*(1/2+δ)) r Y) :
    Stock B F (r*(1/2+δ)) r L (C.area 0) Y where
  inside := h
  Label := Unit
  frozen _ _ := C.pad
  prior _ := held C.pad χ

theorem initial_mass (L : Experiment.Layout m) (h : Y ⊆ C.area 0)
    (χ : Space F (r*(1/2+δ)) r Y) :
    Course.mass (initial C L h χ) = ‖χ‖ := by
  change (∑ _ : Unit, Precision.Activity.size (held C.pad χ)) = ‖χ‖
  rw [Fintype.sum_unique,Precision.Activity.size]
  rw [sum_eq_single (fun _ => C.pad)]
  · rw [held,ite_eq_left rfl]
  · intro w _ hn
    rw [held,ite_eq_right hn,norm_zero]
  exact fun h => (h (mem_univ _)).elim

theorem start_in (hR : R ⊆ C.area 0)
    (hW : W ∈ starts (grid (C.area 0) C.scheme.geometry.positive.le)
      (seedRegister m R) (C.area 0)) :
    R ∪ W ⊆ C.area 0 := union_subset hR (mem_powerset.mp (mem_filter.mp hW).1)

def observed (hR : R ⊆ C.area 0)
    (z : ∀ W : Finset Site, Space F (r*(1/2+δ)) r (R ∪ W)) (X : Finset Site) :=
  ∑ W : ↥(starts (grid (C.area 0) C.scheme.geometry.positive.le)
      (seedRegister m R) (C.area 0)),
    entry C (start_in C hR W.property) (z W.val) (X \ (R ∪ W.val))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child
end
