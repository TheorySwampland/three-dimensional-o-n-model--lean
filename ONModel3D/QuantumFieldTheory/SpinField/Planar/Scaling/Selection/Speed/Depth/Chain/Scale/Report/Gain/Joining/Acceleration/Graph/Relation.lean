module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm

/-! Match finite graph inputs to their magnetic polynomial
before taking the radial state. Only finite linear combinations
are used. The mark weights are stored in the graph atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Network.Flow.Slot (Room Local Mass Placement armLabel)
open Calibration
open Letter.Period.Magnetic.Placement (translate marks_shift)
variable {a γ : ℝ} {η : Wide} {S : Local F u → Prop} {x : Mass F u} {X : Mobius.Table}
    {h : Room F u η γ} {p : Placement F u}


def Safe (x : Local F u) : Prop :=
  ∀ z : Point 2, ‖z‖ ≤ 1/6 → ValidLocal F u (translate z x.val)

inductive Related (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (a : ℝ) (η : Wide)
    (S : Local F u → Prop) : Mass F u → Mobius.Table → Prop
  | atom (x : Local F u) (hx : S x) :
      Related K Δ k a η S (High.atom a η x) (table K Δ k F x.val)
  | zero : Related K Δ k a η S 0 0
  | add {x y X Y} (hx : Related K Δ k a η S x X) (hy : Related K Δ k a η S y Y) :
      Related K Δ k a η S (x+y) (X+Y)
  | smul (c : ℝ) {x X} (hx : Related K Δ k a η S x X) :
      Related K Δ k a η S (c • x) (c • X)

local notation "R" => Related K Δ k a η

namespace Related

theorem sum {ι : Type*} (I : Finset ι) {x : ι → Mass F u} {T : ι → Mobius.Table}
    (hx : ∀ i ∈ I, R S (x i) (T i)) : R S (∑ i ∈ I, x i) (∑ i ∈ I, T i) := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hx i (mem_insert_self _ _)).add (ih (fun j hj => hx j (mem_insert_of_mem hj)))

theorem forget (hx : R S x X) : R (fun _ => True) x X := by
  induction hx with
  | atom x _ => exact .atom x trivial
  | zero => exact .zero
  | add _ _ hu hv => exact hu.add hv
  | smul c _ hu => exact .smul c hu

theorem advance (hx : R S x X) (h : Room F u η γ) (ha : 0 < a) (n : ℕ) :
    R Safe ((a • h.advance n) x) ((a*γ)^(n+1) • program K Δ k F n X) := by
  induction hx with
  | atom x _ =>
    rw [High.advance_atom h ha,← program_arm h.fit h.upper x.property]
    exact .smul _ (.atom (armLabel h.fit h.upper h.lower n x)
      (fun _ hz => Shift.inside h hz x n))
  | zero => rw [map_zero,map_zero,smul_zero]; exact .zero
  | add _ _ hu hv => rw [map_add,map_add,smul_add]; exact hu.add hv
  | smul c _ hu =>
    rw [map_smul,map_smul,smul_comm ((a*γ)^(n+1)) c]
    exact .smul c hu

theorem shift (hx : R Safe x X) (hf : Fit F) {z : Point 2} (hz : ‖z‖ ≤ 1/6) :
    R (fun _ => True) (Shift.move z x) (zoom Δ z 1 X) := by
  induction hx with
  | atom x hx =>
    have he : (Shift.label z x).val = translate z x.val := ite_eq_left (hx z hz)
    have hc : Flow.count (Shift.label z x).val.2 = Flow.count x.val.2 := by
      rw [he]
      simp only [Flow.count,Letter.Period.Magnetic.Placement.translate,Function.comp_apply,marks_shift]
      rfl
    have hm : Shift.move z (High.atom a η x) = High.atom a η (Shift.label z x) := by
      rw [High.atom,High.atom,map_smul,Shift.point_move,hc]
    rw [hm,← displace hf x.property.1,← he]
    exact .atom _ trivial
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ hu hv => rw [map_add,map_add]; exact hu.add hv
  | smul c _ hu => rw [map_smul,map_smul]; exact .smul c hu

end Related
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
