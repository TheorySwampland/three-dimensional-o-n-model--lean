module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Chain

/-! Match finite sums of graph atoms with states of the marked chain
over the reals. The state space needs no norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret

open Network Network.Flow Finset
open Network.Flow.Slot (Local Mass Room armLabel)

variable {κ : Type} {F : Frame κ} {a γ u : ℝ} {η : Wide}
    {H : Type} [AddCommGroup H] [Module ℝ H]
    {f : Local F u → H} {x : Mass F u} {y : H}

inductive Match (a : ℝ) (η : Wide) (f : Local F u → H) : Mass F u → H → Prop
  | atom (w : Local F u) : Match a η f (High.atom a η w) (f w)
  | zero : Match a η f 0 0
  | add {x v y z} (hx : Match a η f x y) (hv : Match a η f v z) : Match a η f (x+v) (y+z)
  | smul (c : ℝ) {x y} (hx : Match a η f x y) : Match a η f (c • x) (c • y)

namespace Match

theorem sum {ι : Type*} (I : Finset ι) {g : ι → Mass F u} {h : ι → H}
    (hg : ∀ i ∈ I, Match a η f (g i) (h i)) :
    Match a η f (∑ i ∈ I, g i) (∑ i ∈ I, h i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hg i (mem_insert_self _ _)).add (ih fun j hj => hg j (mem_insert_of_mem hj))

theorem read (h : Match a η f x y) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Mass F u →L[ℝ] Y) (Q : H →ₗ[ℝ] Y)
    (he : ∀ w, P (High.atom a η w) = Q (f w)) : P x = Q y := by
  induction h with
  | atom w => exact he w
  | zero => rw [map_zero,map_zero]
  | add _ _ hi hj => rw [map_add,map_add,hi,hj]
  | smul c _ hi => rw [map_smul,map_smul,hi]

theorem advance (hx : Match a η f x y) (h : Room F u η γ) (ha : 0 < a)
    (B : Mark.Chain κ ℝ H)
    (hb : ∀ n w, f (armLabel h.fit h.upper h.lower n w) = B.marked n (f w)) (n : ℕ) :
    Match a η f ((a • h.advance n) x) ((B.weighted (a*γ)).marked n y) := by
  induction hx with
  | atom w =>
    rw [High.advance_atom h ha,B.weighted_marked,← hb]
    exact .smul _ (.atom _)
  | zero => rw [map_zero,map_zero]; exact .zero
  | add _ _ hi hj => rw [map_add,map_add]; exact hi.add hj
  | smul c _ hi => rw [map_smul,map_smul]; exact .smul _ hi

end Match

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret
end
