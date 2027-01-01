module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Piece.Charge
import Mathlib.Tactic.Tauto

/-! A local restoration estimate for the endpoints of the
comparison sweep. It uses only the open net and the actual
circular shoulder in the larger disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (frameCharge)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {A B D E F N P Q S T X Y : Set ℂ} {r t R d : ℝ} {p z : ℂ}

local notation "W" => planeNet G.net

theorem split (m : Seamless M) (ho : IsOpen X) (hb : Bornology.IsBounded X)
    (p : ℂ) (hr : 0 < r) :
    M X = join (M (X \ closedBall p r)) (M (X ∩ ball p r)) := by
  rw [← Piece.union m (ho.sdiff isClosed_closedBall) (ho.inter isOpen_ball)
    (hb.subset sdiff_subset) (hb.subset inter_subset_left)]
  refine ((Cell.disk m p hr).remove ho hb).trans (congrArg M ?_)
  rw [frontier,isOpen_ball.interior_eq,closure_ball p hr.ne']
  exact Set.ext fun _ => by simp only [mem_sdiff,mem_union,mem_inter_iff]; tauto

/-- Restore a region in a small disk where it agrees with a true
circle side on the larger disk. The observer is outside that disk. -/
theorem patch (m : Seamless W) (h : Vacuum G.vacuum) (ho : IsOpen Q)
    (hb : Bornology.IsBounded Q) (hn : IsOpen N)
    (hx : Disjoint P X) (hr : 0 < r) (ht : 0 < t) (hs : t ≤ r)
    (hd : Disjoint (ball p r) X) (he : Q ∩ ball p r = N ∩ ball p r)
    (hi : Q \ closedBall p t ⊆ P) :
    chargeAt G.vacuum (W P) (W Q) (W X) ≤
      frameCharge G.vacuum W (N \ closedBall p t) (ball p r) (N ∩ ball p t) := by
  have hl : (Q \ closedBall p t) ∩ ball p r = (N \ closedBall p t) ∩ ball p r := by
    rw [sdiff_inter_right_comm,sdiff_inter_right_comm,he]
  have hy : Q ∩ ball p t ⊆ N ∩ ball p t :=
    fun _ hz => ⟨(he ▸ (show _ ∈ Q ∩ ball p r from ⟨hz.1,ball_subset_ball hs hz.2⟩) :
      _ ∈ N ∩ ball p r).1,hz.2⟩
  have hm : W (Q \ closedBall p t) ≤
      join (W ((N \ closedBall p t) ∩ ball p r)) (W (ball p r)).commutant := by
    rw [← hl]
    exact Strong.Opening.separate_frame m (ho.sdiff isClosed_closedBall) isOpen_ball (Cell.disk m p hr)
  have ht' : Apart (W (N ∩ ball p t)) (W ((N \ closedBall p t) ∩ ball p r)) :=
    m.planar.locality (disjoint_left.mpr fun _ hz hy => hy.1.2 (ball_subset_closedBall hz.2))
  have hk : Apart (W (ball p r)).commutant (W (N ∩ ball p t)) :=
    anti (m.planar.isotone (inter_subset_right.trans (ball_subset_ball hs)))
  refine Tip.Covers.bound ?_ h (m.planar.locality hx)
  refine ⟨m.planar.matrix _ (hn.inter isOpen_ball) (isBounded_ball.subset inter_subset_right),
    ht'.symm.join_left hk,W (Q \ closedBall p t),?_,m.planar.isotone hi,?_,
    join_le.mpr ⟨hm,(m.planar.locality hd.symm).trans (le_join_right ..)⟩⟩
  · rw [← hl]
    exact m.planar.isotone inter_subset_left
  rw [split m ho hb p ht]
  exact join_mono le_rfl (m.planar.isotone hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sweep
end
