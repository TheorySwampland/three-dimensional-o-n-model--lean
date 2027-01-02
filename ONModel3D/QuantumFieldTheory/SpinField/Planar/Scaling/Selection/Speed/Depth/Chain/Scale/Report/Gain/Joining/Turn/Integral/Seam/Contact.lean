module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer

/-! Evaluate the actual response at one root, keeping both colors and the full weighted inner template sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Acceleration.Start.Contact (dual)
open Joint.Density (paid)
open Room (same_weight)

variable (M W)

local notation "A" => F.halo T M.density M.density_weight M.zeroth M.zeroth_weight
local notation "B" => F.contactTerm T M.dual M.dual_weight A M.near M.near_weight
  M.zeroth M.first M.zeroth_weight M.first_weight
local notation "Y" => F.husks T M.zeroth M.zeroth_weight

theorem contact
    (ha : Room.Ample F T F.bound) (w : Flow.Family) (q : Flow.Sphere) (b : Fin 2) (k : Fin d) :
    M.touch.form W ((w,q,b),k) =
      ((A).form W ((w,q,b),k) +
        ((∑ c, -((Y).form W (w,q,c) * M.near.form W (.inr c,b,k))) +
          ∑ i, (dual M).form W (i,b,k) * (F.stems T i M.first M.first_weight).form W (w,q,b))) *
        M.soft.form W () := by
  let p : Rooted × Fin d := ((w,q,b),k)
  have h₁ := abs_one.trans_le ha.bounds.one
  have h₂ : |(-1:ℝ)| ≤ F.bound := (abs_neg _).trans_le h₁
  have h : (B none).form W p = (A).form W p := by
    rw [Frame.contactTerm,paid W _ _ _ _ p (same_weight (F.rest d)
      (m := fun _ => 1) (p := p) h₁),one_mul]
  have hc (c : Fin 2) : (B (some (.inl c))).form W p =
      -((Y).form W (w,q,c) * M.near.form W (.inr c,b,k)) := by
    rw [Frame.contactTerm,paid W _ _ _ _ p (same_weight (F.rest d)
      (m := fun _ => -1) (p := p) h₂),neg_one_mul]
    rfl
  have hi (i : Fin F.ends.count) : (B (some (.inr i))).form W p =
      (dual M).form W (i,b,k) * (F.stems T i M.first M.first_weight).form W (w,q,b) := by
    rw [Frame.contactTerm,paid W _ _ _ _ p (same_weight (F.rest d)
      (m := fun _ => 1) (p := p) h₁),one_mul,mul_comm]
    rfl
  change (∑ a, (B a).form W p) * M.soft.form W () = _
  rw [Fintype.sum_option,Fintype.sum_sum_type,h]
  simp only [hc,hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
