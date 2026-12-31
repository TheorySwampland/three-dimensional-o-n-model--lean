module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

/-! Increase the cost of every item and recompute the endpoint budget.
None of the geometric data or template words change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)

variable {κ : Type} {a u : ℝ} {F : Frame κ} {N : Tuning κ} {K : ℝ}

def frame (F : Frame κ) (ha : 1 ≤ a) (hK : 0 ≤ K) : Frame κ :=
  {F with
    cost := a * F.cost
    cost_pos := mul_pos (one_pos.trans_le ha) F.cost_pos
    bound := K
    bound_nonneg := hK}

theorem fit (ha : 1 ≤ a) (hK : 0 ≤ K) (h : Fit F) : Fit (frame F ha hK) :=
  ⟨h.protect,h.ratio,h.growth,h.tiny,h.inner,h.outer,h.low,h.high⟩

theorem placement (ha : 1 ≤ a) (hK : 0 ≤ K) (p : Slot.Placement F u) :
    Slot.Placement (frame F ha hK) u :=
  ⟨p.lattice,p.localWord⟩

variable {Q : FieldLaw 2} {Δ : ℝ} [Fintype κ] {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

theorem realization (ha : 1 ≤ a) (h : Realization F N (normalizedKernel Q) Δ k f g D) :
    ∀ᶠ K : ℝ in atTop, ∃ hK : 0 ≤ K,
      Realization (frame F ha hK) N (normalizedKernel Q) Δ k f g D := by
  have hs : (frame F ha (le_refl 0)).Soft N := h.soft
  filter_upwards [eventually_ge_atTop (0:ℝ),(fit ha (le_refl 0) h.fit).paid hs] with K hK hp
  exact ⟨hK,h.geometry,h.linear,h.small,fit ha hK h.fit,h.soft,
    ⟨hp.bridge,hp.vacuum,hp.point,hp.probe,hp.outer,hp.long,hp.fine,hp.apart,hp.soft⟩,
    ⟨h.prints.inner,h.prints.outer⟩⟩

theorem paid (ha : 1 ≤ a) (hK : 0 ≤ K)
    (h : Paid (normalizedKernel Q) Δ k F.protect F.ratio.val F.cost a) :
    Paid (normalizedKernel Q) Δ k (frame F ha hK).protect (frame F ha hK).ratio.val
      (frame F ha hK).cost a := by
  intro w hw
  exact (h w hw).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ F.cost_pos.le (le_mul_of_one_le_left F.cost_pos.le ha) _)
    (pow_nonneg (markPrice_pos F.ratio.property).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
