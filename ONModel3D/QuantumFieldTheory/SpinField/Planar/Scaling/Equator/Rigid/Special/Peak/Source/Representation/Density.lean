module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Mollify
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Ring

/-! The mollified readings select one jointly measurable density. Its sharp price is inherited at Lebesgue points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

abbrev Reading := (Point 2 → ℝ) → ℝ

def select (z : Point 2) (L : Reading) (q : Point 2) :=
  limUnder atTop (fun n => L (damp z * sample n q))

def body (z : Point 2) (L : Reading) (q : Point 2) := select z L q / damp z q

theorem body_measurable {L : Point 2 → Reading}
    (hm : ∀ n, Measurable (fun p : Point 2 × Point 2 =>
      L p.1 (damp p.1 * sample n p.2))) :
    Measurable (fun p : Point 2 × Point 2 => body p.1 (L p.1) p.2) := by
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (hm n).stronglyMeasurable)).measurable.div
    damp_joint.continuous.measurable

theorem body_zero (z : Point 2) {L : Reading} (h : ∀ f, L f = 0) : body z L = 0 := by
  funext q
  rw [body,select,show (fun n => L (damp z * sample n q)) = (fun _ : ℕ => (0:ℝ))
    from funext fun _ => h _, tendsto_const_nhds.limUnder_eq, zero_div]
  rfl

variable {z : Point 2} {C : ℝ} {L : Reading}

theorem Control.selects (h : Control z C L) :
    (∀ᵐ q ∂volume, |body z L q| ≤ price C z q) ∧
    ∀ f, SmoothTest f → L (damp z * f) = ∫ q, (damp z * f) q * body z L q := by
  obtain ⟨k,hi,hk⟩ := h.form
  have hp : Integrable (fun q => damp z q * price C z q) := by
    simpa only [Pi.mul_apply,mul_one,abs_of_nonneg (damp_nonneg _ _)] using
      lower_cost (damped z (SmoothTest.const 1)) C
  have ht : ∀ᵐ q ∂volume, Tendsto (fun n => L (damp z * sample n q)) atTop (𝓝 (k q)) := by
    filter_upwards [sample_limit hi] with q hq
    exact hq.congr fun n => (hk _ (sample_test n q)).symm
  constructor
  · filter_upwards [ht,sample_limit hp,volume.ae_ne 0,volume.ae_ne z] with q hq hq' ha hb
    have he := damp_positive ha hb
    rw [body,select,hq.limUnder_eq,abs_div,abs_of_pos he,div_le_iff₀ he,mul_comm]
    refine le_of_tendsto_of_tendsto hq.abs hq' (.of_forall fun n => ?_)
    refine (h.dominated (damped z (sample_test n q))).trans_eq (integral_congr_ae ?_)
    filter_upwards with x
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (damp_nonneg _ _),abs_of_nonneg (sample_nonneg _ _ _)]
    ring
  intro f hf
  refine (hk _ hf).trans (integral_congr_ae ?_)
  filter_upwards [ht,volume.ae_ne 0,volume.ae_ne z] with q hq ha hb
  rw [body,select,hq.limUnder_eq,Pi.mul_apply,mul_comm (damp z q),mul_assoc,
    mul_div_cancel₀ _ (damp_positive ha hb).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
