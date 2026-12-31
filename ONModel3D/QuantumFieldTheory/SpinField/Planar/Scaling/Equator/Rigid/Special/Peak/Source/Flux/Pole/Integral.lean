module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Work
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The positive exponent in the wall estimate forces the
charge on every fixed shell to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Metric
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Stress.WardFlux (specialField special_smooth)
open Stress (Tensor)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
open scoped Topology ContDiff

open Radial.Cylinder (Flat)

variable {d D C M η : ℝ} {T : Point 2 → Tensor} {k : Fin 3}

def area : ℝ := volume.real (region 1 1)

private theorem finite_area : volume (region 1 1) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono ?_) (isCompact_closedBall (0 : Point 2) 2).measure_lt_top
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  simpa only [mul_one] using hx.2

theorem profile_bound (hd : 0 < d) (hD : d ≤ D)
    (h : Flat T (fun y => specialField y k) (region d D))
    (hb : ∀ x ∈ region 1 1, |mean (fun σ => component σ T d k x)| ≤
      C * (4*d)^(2+η) * (M / d^6)) :
    |charge T (fun y => specialField y k) (enlarge D)| ≤
      d^η * (C * 4^(2+η) * M * area) := by
  let F := fun x => mean (fun σ => profile σ T d k x)
  have hz : ∀ x ∉ region 1 1, F x = 0 := by
    intro x hx
    simp [F,mean,profile_zero _ hd hx]
  have he (x) : F x = d^4 * mean (fun σ => component σ T d k x) := by
    simp only [F,mean,profile_eq _ hd,← Finset.mul_sum]
    exact mul_left_comm _ _ _
  rw [← mean_charge hd hD h,← Real.norm_eq_abs,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine (norm_setIntegral_le_of_norm_le_const finite_area (f := F)
    (C := d^4 * (C * (4*d)^(2+η) * (M / d^6))) (fun x hx => ?_)).trans_eq ?_
  · rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hd _)]
    exact mul_le_mul_of_nonneg_left (hb x hx) (pow_pos hd _).le
  change _ * area = _
  rw [Real.mul_rpow (by norm_num) hd.le,Real.rpow_add hd,Real.rpow_two]
  field_simp

theorem vanish {a : ℝ} (hη : 0 < η)
    (h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ T, d ≤ D ∧
      Flat T (fun y => specialField y k) (region d D) ∧
      a = charge T (fun y => specialField y k) (enlarge D) ∧
      ∀ x ∈ region 1 1, |mean (fun σ => component σ T d k x)| ≤
        C * (4*d)^(2+η) * (M / d^6)) : a = 0 := by
  have hzero : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hzero.rpow_const (Or.inr hη.le)).mul_const (C * 4^(2+η) * M * area)
  rw [Real.zero_rpow hη.ne',zero_mul] at ht
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin,h] with d hd he
  obtain ⟨T,hD,hf,rfl,hb⟩ := he
  exact profile_bound hd hD hf hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
