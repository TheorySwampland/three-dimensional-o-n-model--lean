module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Forward

/-! Changing the frame cost and the bound leaves the actual opening unchanged after reindexing the two template labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Values)
open Transfer.RealArc (lift)

variable (hp : G.period = F.period) (hl : G.long = F.long)
    (ha : G.protect = F.protect) (he : G.ends = F.ends)
    (W V : Values) (d : Transfer.Vector F) (A : Transfer.Dual F)

include hp hl ha he

theorem opening_change (n : ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    Transfer.openValue G W (fun i => d (lift he i)) (fun b => A (lift he b.1,lift he b.2)) n V w q =
      Transfer.openValue F W d A n V w q := by
  cases F
  cases G
  dsimp only at hp hl ha he
  subst_vars
  induction n generalizing V w q with
  | zero => rw [Transfer.openValue,Transfer.openValue]; rfl
  | succ n ih =>
    rw [Transfer.openValue,Transfer.openValue]
    simp only [ih]
    rfl

theorem local_change (T : Tuning κ) (L : Table.Map ℕ) (w : Flow.Family) (q : Flow.Sphere) :
    Transfer.localValue G T W V (fun i => d (lift he i))
        (fun b => A (lift he b.1,lift he b.2)) L w q =
      Transfer.localValue F T W V d A L w q := by
  unfold Transfer.localValue
  simp only [opening_change hp hl ha he]
  cases F
  cases G
  dsimp only at hp hl ha he
  subst_vars
  rfl

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
