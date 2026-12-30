module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compactness of the radial contraction follows from the projection estimate on
small disks and the split between strictly nested disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch

open Equator.Rigid.Special.Axis.Dilation (Space Speed)
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (Translation Motion)
open UniqueCFT.Entropy.Pressure (heat)
open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E}
    (S : Space G T R) (h : Speed G T) (hsplit : SplitDisks (disk G))

include h hsplit in
private theorem settle (W : Ultrafilter E) (r : ℝ) (hr : 0 < r) (X : E → E →L[ℂ] E)
    (hX : ∀ i, X i ∈ disk G r) (hn : ∀ i, ‖X i‖ ≤ 1) (f : E)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ y, Tendsto (fun i => heat S.clock (u / 2) (X i f)) W (𝓝 y) := by
  obtain ⟨d,q,hd,hq,hc⟩ := carries S r (r+1)
  obtain ⟨e,he⟩ := hsplit r (r+1) hr (lt_add_one r)
  have hsym : ∀ t, 0 ≤ t → ∀ x y, ⟪x,S.heat.T t y⟫_ℂ = ⟪S.heat.T t x,y⟫_ℂ :=
    (heats h S).symmetric
  refine converges_of_near W fun η hη => ?_
  obtain ⟨Y,hY⟩ := Metric.denseRange_iff.mp (disk_standard h hr).1 f η hη
  obtain ⟨y,hy⟩ := heat_converges S.tube e he hsym hd hq hc W (X := fun i => X i * Y.val)
    (fun i => mul_mem (hX i) Y.property) (C := ‖Y.val‖)
    (fun i => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hn i))) hu hu'
  refine ⟨fun i => heat S.clock (u/2) (X i (Y.val G.vacuum)), fun i => ?_, y, hy⟩
  rw [← map_sub,← map_sub]
  rw [dist_eq_norm] at hY
  exact ((heats h S).contract _ (by positivity) _).trans (((X i).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hn i)).trans hY.le))

include hsplit in
/-- The projection test is used only on the complement of a split projection. -/
theorem of_small (hΩ : ‖G.vacuum‖ = 1)
    (he : ∀ r, 0 < r → ∀ A ∈ (disk G r).commutant, (inversion h).push A ∈ disk G r⁻¹)
    (hc : ∀ δ > (0:ℝ), ∃ s, 0 < s ∧ ∀ Q ∈ disk G s, IsStarProjection Q →
      ∀ x, ‖x‖ ≤ 1 → ‖Q (heat S.clock 1 x)‖ ≤ ‖Q G.vacuum‖ + 4 * δ) :
    Pinched (inversion h) (heat S.clock) (disk G) := by
  refine ⟨he,settle S h hsplit,fun q η hq hη => ?_⟩
  obtain ⟨s,hs,hc⟩ := hc (η / 8) (by positivity)
  refine pinch_of_control hΩ (heats h S) (fun t r _ => disk_dilate h S t r) hsplit hq
    ⟨s,hs,1,fun _ => G.vacuum,η / 2,half_pos hη,fun Q hQ hq' hfix => ⟨0,fun y hy => ?_⟩⟩
  have h₁ : lowered (scaling h) 0 Q = Q := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [lowered,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,neg_zero,(scaling h).zero]
    rfl
  have h₂ := hc (1-Q) (sub_mem (one_mem _) hQ) hq'.one_sub y hy
  rw [sub_apply,one_apply_eq_self,sub_apply,one_apply_eq_self] at h₂
  rw [h₁]
  have h₃ : ‖G.vacuum - Q G.vacuum‖ ≤ η / 2 := hfix 0
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch
end
