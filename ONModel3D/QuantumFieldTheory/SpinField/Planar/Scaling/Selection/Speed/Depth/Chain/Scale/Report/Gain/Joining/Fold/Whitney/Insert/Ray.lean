module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Scale
import Mathlib.Tactic.Linarith

/-! Each subexponential scalar row has a single power allowance on the larger disk in the original variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Real WordJet PowerSeries
open Meet (PositiveScale)
open Lag.Recenter (room room_positive pay_room)
open Selection.Path.Move (Agree)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a : σ → ℝ}
    {p q p' q' : σ → Direction} {P Q : ℕ}

open Meet (jet)
open Lag.Recenter (weighted_bound weighted included)
open Meet.Green (Controlled rate_pos)
open Selection.Path.Series (Family)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : σ → X} {H : Family σ X ℝ}

omit [NormedSpace ℝ X] in
theorem reserves (ha : PositiveScale f a) (hx : x =O[f] a) :
    ∀ᶠ u in f, ‖x u‖ ≤ room a u := by
  filter_upwards [included ha hx,ha.window_top.eventually_ge_atTop 20] with u hu hw
  refine hu.trans ?_
  rw [room,Meet.rate,Lag.Recenter.window_radius,Lag.Recenter.radius,Meet.rate,exp_le_exp]
  linarith only [hw]

theorem debit_one (ha : PositiveScale f a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : σ → E}
    (h : (fun u => a u • z u) =O[f] fun _ => (1:ℝ)) : z =O[f] debit a 1 := by
  obtain ⟨C,_,hc⟩ := h.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [ha.pos,hc.bound] with u hu h
  rw [norm_smul,norm_one,mul_one,Real.norm_of_nonneg hu.le,mul_comm] at h
  rw [debit,pow_one,norm_inv,Real.norm_of_nonneg hu.le,← div_eq_mul_inv]
  exact (le_div_iff₀ hu).mpr h

theorem ray_cost (ha : PositiveScale f a) (hx : x =O[f] a)
    (hh : Controlled f (Lag.Recenter.radius a) H) :
    Cost f a (fun u => Profile.ray (H u) (x u)) 1 := by
  intro k
  simp only [testNorm,radius_eq,realNorm_eq,Profile.ray,coeff_mk]
  refine IsBigO.fun_sum (A := fun i u => |H u i (fun _ => x u)| * |(room a u)⁻¹|^i) ?_
  intro i _
  have hp : (fun u => H u i) =O[f] debit a 1 :=
    debit_one ha (weighted_bound ha hh i)
  refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_) hp.norm_left
  filter_upwards [reserves ha hx,(room_positive ha).pos] with u hu hv
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)),
    abs_of_pos (inv_pos.mpr hv),← Real.norm_eq_abs]
  have he : ‖H u i (fun _ => x u)‖ ≤ ‖H u i‖ * ‖x u‖^i := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using (H u i).le_opNorm (fun _ => x u)
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg (inv_pos.mpr hv).le _)).trans ?_
  rw [mul_assoc,← mul_pow,← div_eq_mul_inv]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (div_nonneg (norm_nonneg _) hv.le) ((div_le_one hv).mpr hu))

theorem ray_value (H : Family σ X ℝ) (x : σ → X) (k : ℕ) :
    value (fun u => Profile.ray (H u) (x u)) k = jet H k x := by
  funext u
  simp only [value,WordJet.read,Profile.ray,coeff_mk,Meet.jet_eq_sum,Meet.term]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
