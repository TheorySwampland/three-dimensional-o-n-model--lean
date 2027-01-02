module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Front

/-! Expand an arbitrary marked state into ordinary exterior words by following its actual inclusion tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

variable [Fintype κ] (s : Mark.Book κ) (L : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ))

theorem packet (q : Sphere) (hy : y ∈ supported c r) (n : ℕ)
    (hq : ∀ j < n, r + q.2.val * F.ratio.val^j < ‖q.1-c‖) :
    s.packet L D F.ratio q y n ∈ supported c r := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [Book.packet,Book.erase]
    refine (supported c r).sub_mem (ih (fun j hj => hq j (Nat.lt_succ_of_lt hj)))
      ((supported c r).sum_mem fun i _ => (supported c r).smul_mem _ ?_)
    exact front s _ _ (hq n (Nat.lt_succ_self n))

theorem step (i : Item) (hy : y ∈ supported c r)
    (hi : r + i.last F.ratio.val < ‖i.center-c‖) :
    s.rule L D F.ratio (token ℝ) i y ∈ supported c r := by
  cases i with
  | inl t =>
    apply mul_mem _ hy
    apply token_mem
    have h : r + t.2.1.val < ‖t.1-c‖ := hi
    exact (lt_add_of_pos_right _ t.2.1.property).trans
      (h.trans_le (Collision.norm_le_radius _))
  | inr t =>
    apply packet s L D _ hy
    intro j hj
    apply lt_of_le_of_lt _ hi
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ F.ratio_ge (Nat.le_of_lt_succ hj)) t.2.1.property.le)

theorem supported_state (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (h : ∀ i, r + (w.2 i).last F.ratio.val < ‖(w.2 i).center-c‖) :
    s.state L D F w ∈ supported c r := by
  obtain ⟨a,ha,he⟩ := s.evaluates L D hf hw
  have hs : ∀ i ∈ Tree.nodes w, a i ∈ supported c r := by
    refine Tree.branch_induction (s := Tree.nodes w) hf.one F.ratio_ge fun i hi ih => ?_
    rw [ha i hi]
    obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp hi
    exact step s L D _ (bundle ih) (h j)
  rw [he]
  exact bundle fun i hi => hs i (Tree.mem_children.mp hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
