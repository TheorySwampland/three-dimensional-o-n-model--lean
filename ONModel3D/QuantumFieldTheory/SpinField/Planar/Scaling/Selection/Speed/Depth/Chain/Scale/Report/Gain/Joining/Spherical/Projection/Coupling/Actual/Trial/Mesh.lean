module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Ratio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One slot scale works for all supports inside the receiving chart and
all physical radii at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow
open Registration (Model)
open Shield.Frontier.Letter.Activation.Route.Trace
open scoped Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {D : ℝ} {n j : ℕ}

variable (h : ChartMesh M D n j)

include h

theorem ChartMesh.room_at (hp : G.period = F.period) (hl : G.long = F.long)
    (hg : 2*M.guard ≤ G.protect) {u r : ℝ} (hu : u ≤ 1) {X : Finset Site}
    (hc : ∀ x ∈ X, u+|r| * ‖x‖ ≤ (n:ℝ)/(D*F.ratio.val)) :
    Chart.Room M G u r X n (Slot.scale F j) := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.size
  have hd := (by norm_num : (0:ℝ) < 16).trans_le h.cells
  have hB := mul_pos hd F.ratio.property
  have hs := mul_le_of_le_one_right (Slot.scale F j).property.le hu
  refine ⟨hp,hl,hg,h.size,⟨_,Slot.scale_lattice F j⟩,
    hs.trans (Slot.scale_le_one ..),?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_right h.room (one_div_nonneg.mpr hn.le)
    rw [add_mul,← mul_div_assoc (2:ℝ),mul_one] at ht
    exact (add_le_add le_rfl (hs.trans h.upper.le)).trans ht
  intro x hx
  have ht := h.upper.le
  rw [← mul_div_assoc,mul_one] at ht
  refine (mul_le_mul_of_nonneg_left (hc x hx) (Slot.scale F j).property.le).trans ?_
  refine (mul_le_mul_of_nonneg_right ht (div_nonneg hn.le hB.le)).trans ?_
  rw [div_mul_div_cancel₀ hn.ne',div_self hB.ne']

omit h in
theorem chart_support (F : Frame κ) (hD : 0 < D) (u r : ℝ) (X : Finset Site) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ X, u+|r| * ‖x‖ ≤ (n:ℝ)/(D*F.ratio.val) := by
  refine (eventually_all_finset X).mpr fun x _ => ?_
  have hp := mul_pos hD F.ratio.property
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((u+|r| * ‖x‖)*(D*F.ratio.val))).mono
    fun _ hn => (le_div_iff₀ hp).mpr hn

omit h in
theorem rooms (hD : 16 ≤ D) (hr : 2 + D*F.ratio.val ≤ M.radius)
    (hp : G.period = F.period) (hl : G.long = F.long) (hg : 2*M.guard ≤ G.protect)
    (r : ℝ) (X : Finset Site) :
    ∀ᶠ n : ℕ in atTop, ∃ j, ChartMesh M D n j ∧
      ∀ u ≤ (1:ℝ), ∀ V ⊆ X, Chart.Room M G u r V n (Slot.scale F j) := by
  have hd := (by norm_num : (0:ℝ) < 16).trans_le hD
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop M.radius,
    chart_support F hd 1 r X] with n hn hc
  obtain ⟨j,hj⟩ := chart_mesh hD hr hn
  refine ⟨j,hj,fun u hu V hv => hj.room_at hp hl hg hu ?_⟩
  exact fun x hx => (add_le_add hu le_rfl).trans (hc x (hv hx))

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
