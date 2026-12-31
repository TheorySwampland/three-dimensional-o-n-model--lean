module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Dilation
import Mathlib.Tactic.Linarith

/-! For a fixed displacement the shrinking template eventually
avoids the origin. When the displacement vanishes it already
avoids the origin at every finite depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Filter
open scoped Topology

open Network Mobius
open Mobius.Table (Clean Converges act state inner_state zoom zoom_zero stretch stretch_stretch)
open QFTInfra.Foundation (Point radius)
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open scoped InnerProductSpace
variable {K : Kernel 2} {Δ : ℝ} {X Y : Mobius.Table} {T S : ℕ → Mobius.Table}

open Current.Multiple (norm_le_radius radius_le_norm)
open Network.Flow (Frame Fit stretch_one)
open Mobius.Table (clean_mono clean_push)

variable {κ : Type} {F : Frame κ}

theorem unit_eq (n : ℕ) :
    (unitStep F Δ ^ n) X = stretch Δ (F.ratio.val⁻¹ ^ n) X := by
  induction n with
  | zero => rw [pow_zero,pow_zero,stretch_one]; rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ']
    exact stretch_stretch Δ (inv_pos.mpr F.ratio.property)
      (pow_pos (inv_pos.mpr F.ratio.property) _) _

theorem shrink_inner (hx : X ∈ Clean (Inner 0 1)) (n : ℕ) :
    (unitStep F Δ ^ n) X ∈ Clean (Inner 0 1) := by
  have ht := pow_pos (inv_pos.mpr F.ratio.property) n
  have hu := pow_le_one₀ (n := n) (inv_pos.mpr F.ratio.property).le
    (inv_le_one_of_one_le₀ F.ratio_ge)
  rw [unit_eq,stretch]
  refine clean_mono ?_ (clean_push _ (smul_right_injective _ ht.ne').injOn hx)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨smul_ne_zero ht.ne' hx.1,?_⟩
  have hx' : QFTInfra.Foundation.radius x < 1 := by simpa only [sub_zero] using hx.2
  rw [sub_zero,Stress.Geometry.radius_smul ht.le]
  exact (mul_lt_mul_of_pos_left hx' ht).trans_le (by rw [mul_one]; exact hu)

theorem eventually_shift (hF : Fit F) {z : Point 2} (hz : ‖z‖ ≤ 1/6) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ Clean (Inner 0 1),
      zoom Δ z 1 ((unitStep F Δ ^ n) X) ∈ Clean (Inner 0 1) := by
  by_cases he : z = 0
  · subst z
    exact .of_forall fun n X hX => by rw [zoom_zero,stretch_one]; exact shrink_inner hX n
  have hB : 1 < F.ratio.val := by nlinarith only [hF.protect,hF.ratio]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr F.ratio.property).le
    (inv_lt_one_of_one_lt₀ hB)
  filter_upwards [ht.eventually_lt_const (norm_pos_iff.mpr he)] with n hn X hX
  let r := F.ratio.val⁻¹ ^ n
  have hp : 0 < r := pow_pos (inv_pos.mpr F.ratio.property) n
  rw [unit_eq,← zoom_zero,Mobius.Table.zoom_zoom Δ _ _ one_pos hp,smul_zero,add_zero,one_mul,
    zoom]
  refine clean_mono ?_ (clean_push _ ((add_right_injective z).comp
    (smul_right_injective _ hp.ne')).injOn hX)
  rintro _ ⟨x,hx,rfl⟩
  have hu : QFTInfra.Foundation.radius x < 1 := by simpa only [sub_zero] using hx.2
  have hd : QFTInfra.Foundation.radius (r • x) < ‖z‖ := by
    rw [Stress.Geometry.radius_smul hp.le]
    exact (mul_lt_mul_of_pos_left hu hp).trans (by rw [mul_one]; exact hn)
  refine ⟨fun h => ?_,?_⟩
  · have hh : z = -(r • x) := eq_neg_of_add_eq_zero_left h
    have hh' := congrArg norm hh
    rw [norm_neg] at hh'
    exact (hd.trans_le hh'.le).not_ge (norm_le_radius _)
  rw [sub_zero]
  exact (radius_triangle z (r • x)).trans_lt (by linarith only [hd,hz,radius_le_norm z])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
