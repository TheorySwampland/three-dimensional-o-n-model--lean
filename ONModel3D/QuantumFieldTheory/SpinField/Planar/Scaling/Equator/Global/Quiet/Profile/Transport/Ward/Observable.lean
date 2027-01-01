module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Effect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uncut derivative is a jointly measurable observable with
an absolute bound at each fixed lattice resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Rigid.Special.Source.Insertion (point_bounded point_le)

theorem derivative_control (hρ : 0 < F.ρ) (i : Fin 3) :
    (∀ x, IsBoundedObservable (derivative F x i)) ∧
    ∀ x σ, |derivative F x i σ| ≤ F.ρ⁻¹ * Gradient.size i * (amp F.ν F.t)⁻¹ := by
  have h (x : Point 2) : ∃ n : ℕ, F.Covers x (box n) :=
    ⟨_,Frame.covers_box (Nat.le_ceil _)⟩
  refine ⟨fun x => Gradient.bounded hρ (h x).choose_spec i,?_⟩
  intro x σ
  obtain ⟨n,hn⟩ := h x
  have hp := amp_pos F.ν F.t
  rw [Gradient.derivative_sum hρ hn]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Gradient.fraction_cost hρ hn i) (inv_pos.mpr hp).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  have hc : ‖(σ z).val 0‖ ≤ 1 := (PiLp.norm_apply_le _ 0).trans_eq (norm_eq_of_mem_sphere _)
  rw [Real.norm_eq_abs] at hc
  rw [abs_mul,abs_div,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hc hp.le).trans_eq (one_div _)) (abs_nonneg _)

theorem derivative_continuous (hρ : 0 < F.ρ) (i : Fin 3) (σ : SpinConfiguration 2) :
    Continuous (fun x => derivative F x i σ) :=
  ((Frame.point_smooth hρ σ).continuous_fderiv (by simp)).clm_apply continuous_const

theorem derivative_joint (hρ : 0 < F.ρ) (i : Fin 3) :
    Measurable (Function.uncurry (fun x => derivative F x i)) :=
  measurable_uncurry_of_continuous_of_measurable (derivative_continuous hρ i)
    (fun x => ((derivative_control hρ i).1 x).1)

theorem effect_bounded (hρ : 0 < F.ρ) (a : Velocity) (ω : Point 2 → ℝ) (x : Point 2) :
    IsBoundedObservable (effect F a ω x) :=
  (IsBoundedObservable.finsetSum _
    (fun i => ((derivative_control hρ i).1 x).smul (a.value x i)) _).add
    (((point_bounded hρ x).smul _).smul _)

theorem effect_continuous (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (a : Velocity) (hω : Continuous ω) (σ : SpinConfiguration 2) :
    Continuous (fun x => effect F a ω x σ) := by
  simp only [effect,action,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hc := (Rigid.Special.Source.Insertion.continuous_codim hν).comp
    ((continuous_const (y := F.t)).add hω)
  exact (continuous_finsetSum _ fun i _ =>
    (smooth_value a i).continuous.mul (derivative_continuous hρ i σ)).add
    ((weight_continuous a).mul ((continuous_const.sub hc).mul
      (Frame.point_smooth hρ σ).continuous))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
