module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Mesh
import Mathlib.Tactic.Linarith

/-! The weak observation loss and the mark compensation leave a common
chart budget for every width used by the spherical evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow
open Registration (Model)
open Shield.Frontier.Letter.Activation.Route.Trace
open scoped Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {D : ℝ} {n j : ℕ}

variable (h : ChartMesh M D n j) {o : F.Tables} {l : Grade.Gain F o}
    {μ a θ : Wide}

include h

theorem ChartMesh.budget (hp : G.period = F.period) (hl : G.long = F.long)
    (hm : M.mark = Mixed.Magnetic.mark l μ)
    (hc : M.cost ≤ G.cost) (hs : 32^3*μ.val ≤ M.loss)
    (ha : a.val ≤ 2*M.loss) (hθ : 32^3*(2*M.loss) ≤ θ.val) :
    Chart.Budget M G n (Slot.scale F j) a θ l.a := by
  have hr : F.ratio.val = G.ratio.val := by
    change F.period^F.long = G.period^G.long
    rw [hp,hl]
  have hl' := mul_le_mul_of_nonneg_right h.cells
    (one_div_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  exact Chart.Budget.of_mark hm hc hr h.fine (hl'.trans h.lower)
    (by linarith only [ha,hθ]) (by linarith only [hs,ha,hθ,μ.nonneg])

theorem ChartMesh.depth (k : ℕ) (hk : D*F.ratio.val^(k+1) ≤ (n:ℝ)) :
    k ≤ j := by
  have hd := (by norm_num : (0:ℝ) < 16).trans_le h.cells
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.size
  have ht := h.upper
  rw [Slot.scale_val,← one_div,← mul_div_assoc,mul_one,div_lt_div_iff₀
    (pow_pos F.ratio.property j) hn,one_mul,mul_assoc,← pow_succ'] at ht
  by_contra! hj
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ F.ratio_ge (Nat.succ_le_succ hj.le)) hd.le)) (hk.trans_lt ht)

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
