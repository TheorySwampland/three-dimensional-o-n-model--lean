module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Tiny
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
import Mathlib.Tactic.Linarith

/-! Tune both end words on the prescribed lattice. One unmarked contraction fits every interior point configuration in the local cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Filter Slot Joint.Detect
open Current.Multiple (norm_le_radius)
open QFTInfra.Foundation (radius)
open scoped Topology

variable {u : ℝ}

theorem outside_unit (F : Frame κ) (x : Label) :
    ∃ τ : Spacing, Mark.Book.Remote F (reverse x τ) := by
  have hl := tiny_legal F (w := reverse x Frame.unit.2) x.val.outer_distinct
  have ht : Tendsto (fun n => 1 + F.protect * (F.finer n).val) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using ((fine F).const_mul F.protect).const_add 1
  have hu := eventually_all.mpr fun i => ht.eventually_lt_const (x.val.outside i)
  obtain ⟨n,hn,hu⟩ := (hl.and hu).exists
  exact ⟨F.finer n,hn,fun _ => tuned_of_power F (lattice F n),fun i => Or.inl (hu i)⟩

theorem small_unit (hf : Fit F) (hu : 1/3 ≤ u) (y : Label) :
    ∃ σ : Spacing, ValidLocal F u (shrinkBy (lens F.ratio 1) (direct y σ)) := by
  have hl := tiny_legal F (w := direct y Frame.unit.2) y.val.distinct
  have ht : Tendsto (fun n => F.protect * (F.finer n).val) atTop (𝓝 0) := by
    simpa only [mul_zero] using (fine F).const_mul F.protect
  obtain ⟨n,hn,ht⟩ := (hl.and (ht.eventually_lt_const one_pos)).exists
  have he : lens F.ratio 1 = Slot.scale F 1 := by
    apply Subtype.ext
    rw [scale_val,Letter.Period.Magnetic.Short.lens_val,pow_one,pow_one]
  rw [he]
  refine ⟨F.finer n,(legal_scale _ _).mpr hn,
    tuned_shrink F (scale_lattice F 1) (fun _ => tuned_of_power F (lattice F n)),fun i => ?_⟩
  change ‖(Slot.scale F 1).val • y.val.point i‖ +
    F.protect * ((Slot.scale F 1).val * (F.finer n).val) < u
  rw [norm_smul_of_nonneg (Slot.scale F 1).property.le,mul_left_comm F.protect,← mul_add,
    scale_val,pow_one,← div_eq_inv_mul]
  have hy := (norm_le_radius _).trans_lt (y.val.inside i)
  refine lt_of_lt_of_le ?_ hu
  rw [div_lt_iff₀ F.ratio.property]
  linarith only [hy,ht,hf.protect,hf.ratio_ge]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
