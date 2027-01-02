module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
import Mathlib.Tactic.Linarith

/-! A pointwise bound on the support controls the normal functional, including signed measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (union)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {r s B C D K : ℝ}
    {P Q R : Graph → Prop} {U V W : Graph → ℝ} {x y : Space M r}

theorem clamp (T : Table.Map Graph) (h : ∀ g, P g → |T g| ≤ B) (hb : 0 ≤ B) :
    ∃ T' : Table.Map Graph, (∀ g, P g → T g = T' g) ∧ ‖T'‖ ≤ B := by
  let f := fun g => max (-B) (min B (T g))
  have hm : Measurable f := measurable_const.max (measurable_const.min (Table.measurable _))
  have hu : ∀ g, ‖f g‖ ≤ B := by
    intro g
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left ..,max_le (by linarith only [hb]) (min_le_left ..)⟩
  refine ⟨Table.ofBound f hm B hu,?_,(Table.norm_le hb).mpr hu⟩
  intro g hg
  obtain ⟨hl,hr⟩ := abs_le.mp (h g hg)
  rw [Table.ofBound_apply]
  unfold f
  rw [min_eq_right hr,max_eq_right hl]

theorem limit {v : N Graph} {f : N Graph → ℝ} (hv : Carried P v) (hf : Tested f)
    (M : Model F) (s : ℝ) (hB : 0 ≤ B) (h : ∀ g, P g → |f (M.raw s g)| ≤ B * M.price s g) :
    |f v| ≤ B * ‖v‖ := by
  obtain ⟨T,hT⟩ := hf
  have he (g : Graph) (hg : P g) : |T g| ≤ B := by
    have hh := h g hg
    rw [hT,Model.raw,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul,abs_mul,
      abs_of_pos (M.price_pos _ _),mul_comm] at hh
    exact le_of_mul_le_mul_right hh (M.price_pos _ _)
  obtain ⟨T',hh,hn⟩ := clamp T he hB
  have hz := hv (T-T') (fun g hg => sub_eq_zero.mpr (hh g hg))
  rw [map_sub] at hz
  rw [hT,sub_eq_zero.mp hz,← Real.norm_eq_abs,mul_comm]
  refine ((N.eval _ v).le_opNorm T').trans (mul_le_mul ?_ hn (norm_nonneg _) (norm_nonneg _))
  exact ((N.eval _).le_opNorm v).trans
    ((mul_le_mul_of_nonneg_right (N.norm_eval_le _) (norm_nonneg _)).trans_eq (one_mul _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Estimate
end
