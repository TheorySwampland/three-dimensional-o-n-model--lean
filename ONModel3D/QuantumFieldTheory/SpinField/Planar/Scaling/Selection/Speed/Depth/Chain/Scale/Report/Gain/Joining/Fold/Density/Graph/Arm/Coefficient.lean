module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Split

/-! Recover the coefficient at a retained lag before multiplying
the signed lower column. The inverse still belongs to the bottom
of this particular limb. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Reconcile
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {b : Book κ} {F : Frame κ} {S : Relay.System Ω κ} {V : Leg → Ω → Direction}
    {g : Sphere} {l n : ℕ}

local notation "L" => reader S.law V

theorem Mounted.coefficient (h : Mounted b F S V g n) (he : F.ends = b.ends)
    (hl : l < n) (X : Space Direction) (c : κ) (q : ℕ) :
    Relay.Era.arm S F.ratio.val
      (place V X - fun _ => S.law.law (place V X)) n l c q =
      coeff q (L (X * current b F L g l c)) := by
  have hn : n-(l+1)+1+l = n := by omega
  rw [Relay.Era.arm,Relay.System.term,Relay.System.bridge,pair_current,
    show n-(n-(l+1)) = l+1 by omega]
  refine congrArg (coeff q) (congrArg (_ * ·) (sum_congr rfl fun a _ => ?_))
  rw [h.centered he hn,(h.base hn).inverse]

theorem Mounted.recent (h : Mounted b F S V g n) (he : F.ends = b.ends)
    {m : ℕ} (hm : m ≤ n) (X : Space Direction) (U : ℕ → κ → ℕ → ℝ) (k : ℕ) :
    Relay.Era.recent (Relay.Era.arm S F.ratio.val
      (place V X - fun _ => S.law.law (place V X)) n) U m k =
      Relay.Era.recent (fun l c q => coeff q (L (X * current b F L g l c))) U m k := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun l hl => sum_congr rfl fun _ _ => ?_
  rw [h.coefficient he ((mem_range.mp hl).trans_le hm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
