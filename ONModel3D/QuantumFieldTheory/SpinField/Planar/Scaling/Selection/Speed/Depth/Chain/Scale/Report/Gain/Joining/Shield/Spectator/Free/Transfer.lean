module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Protect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier

/-! Carry the reserve through a change of grading or embedding. Lowering protection keeps the original local or multicell drawing and its exact slot price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

namespace Network.Flow

variable {κ : Type} {F G : Frame κ} {A U u : ℝ}

theorem Fit.same_ends (h : Fit {F with protect := U})
    (hp : G.period = F.period) (hl : G.long = F.long) (he : G.ends = F.ends) :
    Fit {G with protect := U} := by
  have hr : G.ratio.val = F.ratio.val := by
    change G.period ^ G.long = F.period ^ F.long
    rw [hp,hl]
  refine ⟨h.protect,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show U^2 < F.ratio.val from h.ratio).trans_eq hr.symm
  · exact (show 4 * Real.exp 1 ≤ F.ratio.val from h.growth).trans_eq hr.symm
  · change U * G.ends.unit.val < 1/4
    rw [he]
    exact h.tiny
  · change ∀ i, (G.ends.inner i).Clear U G.ends.unit
    rw [he]
    exact h.inner
  · change ∀ i, (G.ends.outer i).Clear U G.ends.unit
    rw [he]
    exact h.outer
  · change ∀ i j, QFTInfra.Foundation.radius ((G.ends.inner i).point j) < 1/2
    rw [he]
    exact h.low
  change ∀ i j, 2 < QFTInfra.Foundation.radius ((G.ends.outer i).point j) ∧
    QFTInfra.Foundation.radius ((G.ends.outer i).point j) < 4
  rw [he]
  exact h.high

theorem Slot.ValidLocal.lower {w : Family} (h : Slot.ValidLocal F u w)
    (ha : 0 < A) (hle : A ≤ F.protect) : Slot.ValidLocal {F with protect := A} u w :=
  ⟨h.1.lower ha F.ratio.property hle,h.2.1,fun i =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle
      ((w.2 i).last_positive F.ratio.property).le)).trans_lt (h.2.2 i)⟩

theorem Slot.protect_price (F : Frame κ) (A η : ℝ) (w : Family) :
    Slot.price {F with protect := A} η w = Slot.price F η w := rfl

end Network.Flow

namespace Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Network.Flow

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X : Finset Site} {w : Network.Flow.Family}

theorem Carrier.lower (h : Carrier F u r X w) (ha : 0 < A) (hle : A ≤ F.protect) :
    Carrier {F with protect := A} u r X w := by
  refine ⟨h.1.lower ha F.ratio.property hle,h.2.1,fun i => ?_⟩
  obtain ⟨z,hz,hy⟩ := h.2.2 i
  exact ⟨z,hz,(add_le_add le_rfl (mul_le_mul_of_nonneg_right hle
    ((w.2 i).last_positive F.ratio.property).le)).trans_lt hy⟩

end Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
