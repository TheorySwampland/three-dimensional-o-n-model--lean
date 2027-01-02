module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Drift.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Column
import Mathlib.Tactic.Positivity

/-! Pass from the two oriented unit shells to the long shell without replacing either reference by the other. This identifies the finite measured correction in the boundary equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open WordJet
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable (u : Column J) (a : Color J)
    (f : Sphere → ℕ → J) (g : Sphere) (c d : Fin 2)

def Grouped : Prop :=
  ∀ g n, average u g c d n = ∑ i ∈ range F.long, f g (n*F.long+i)

omit [Algebra ℝ J] in
theorem group (T : ℕ) :
    (∑ j ∈ range (T*F.long), f g j) =
      ∑ n ∈ range T, ∑ i ∈ range F.long, f g (n*F.long+i) := by
  induction T with
  | zero => rw [zero_mul,sum_range_zero,sum_range_zero]
  | succ T ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ T]

theorem aligned (h : Grouped F u f c d) {T : ℕ} (ht : 2 ≤ T) :
    change F u a g c d T =
      gap F f (fun q => a q d c) g F.long (T*F.long) := by
  have he : T*F.long-F.long = (T-1)*F.long := by rw [Nat.sub_mul,one_mul]
  have hs : earlier F g F.long = F.sink 1 g := by
    simpa only [one_mul] using earlier_sink F g 1
  have hm (q : Sphere) (p : ℕ) (hp : p ≠ 0) :
      reference u a q c d p = value f (fun z => a z d c) q (p*F.long) := by
    rw [reference,ite_eq_right hp,value,group]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => h q i)
  rw [change,gap,he,hs,hm g T (by omega),hm _ (T-1) (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift
end
