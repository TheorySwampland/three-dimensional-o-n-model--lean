module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed reference ball needs no limiting mixed table. Away
from the two holes use the two-spin quotient at the inner wall,
then sum with the physical cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (threshold minimum allowance allowance_pos cost
  spread_pos sum_tail remote Remote decay_nonneg)
open Rigid.Special.Source.Reference renaming spread → spanBound
open scoped Topology

variable {F : Frame} {ν : State} {B h L R C D J K P M c a r s v : ℝ} {w : Site}

theorem traceSum_local (E : Count.Estimate F.ν) (hD : 0 < D)
    (hc : Gap.Compact.ProductControl F.ν D)
    (he : F.Reference w (Count.inner (exp F.t) h) J) (hJ : 0 ≤ J)
    (hh : 0 < h) (ht : 128 ≤ h*exp F.t) (hw : 8*h ≤ ‖F.position w‖)
    (hR : 1 ≤ R*exp F.t)
    (hx : IsBoundedObservable F.A)
    (hs : DependsOn F.A (box (Count.inner (exp F.t) h) : Set Site))
    (hp : prediction F.A (Count.inner (exp F.t) h) ≤ P) :
    |F.traceSum R h w| ≤ (27*9^3*R^3)*(D^3*E.B^2*J*P) := by
  have h₀ : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans_le hR) (exp_pos _).le
  have hP := (prediction_nonneg ..).trans hp
  have hB := E.positive
  have h₁ (z : Site) : |F.traceWeight R h w z| ≤ ((exp F.t)^3)⁻¹ := by
    obtain ⟨ha,hb⟩ := cut_mem h (F.position z)
    obtain ⟨hc',hd⟩ := cut_mem h (F.position z - F.position w)
    have h₁ := (F.clip_cut h₀).bound z
    rw [traceWeight,abs_mul,abs_of_nonneg h₁.1]
    exact (mul_le_of_le_one_right h₁.1 (abs_le.mpr
      ⟨by linarith only [hb,hd],by linarith only [ha,hc']⟩)).trans h₁.2
  have h₂ (z : Site) : |F.traceWeight R h w z * F.traceTerm w z| ≤
      ((exp F.t)^3)⁻¹ * (D^3*E.B^2*J*P) := by
    by_cases hz : F.traceWeight R h w z = 0
    · rw [hz,zero_mul,abs_zero]
      positivity
    have ho := traceWeight_apart hh ht hw hz
    rw [abs_mul]
    exact mul_le_mul (h₁ z) (he.triple E hc hD ho.1 ho.2 hx hs hp)
      (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun z _ => h₂ z)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (extent_volume hR) (by positivity)

theorem WindowPrice.fixed (p : WindowPrice F.ν K) (E : Count.Estimate F.ν)
    (hD : 0 < D) (hc : Gap.Compact.ProductControl F.ν D)
    (ht : threshold 64 (-B) ≤ F.t) (hs : |s| ≤ B) (hv : |v| ≤ 1)
    (hh : 0 < h) (hb : h ≤ traceRadius (-B)) (hR : 1 ≤ R*exp F.t)
    (hu : 128 ≤ h*exp F.t) (hi : h/64 ∈ Icc (exp (-(c*M))) (exp (c*M)))
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hP : 0 ≤ P) (ha : 0 < a)
    (hf : Primitive F.ν F.V (exp F.t) M c P r a F.A) :
    |F.traceSum R h (F.tracePoint s v)| ≤
      (27*9^3*R^3)*(D^3*E.B^2*traceBudget K B (h/64) *
        (P*a*((h/64)^3)⁻¹*(h/64)^(-(1/2:ℝ)))) := by
  have hd : 0 < h/64 := by positivity
  obtain ⟨he,hw,_⟩ := p.interval (F := F) rfl ht hs hv hd
    (by linarith only [hb,hh]) (by linarith only [hu])
  have hy := hf.reading _ hi
  have hz : h/64 ≤ 1 := by linarith only [hb,traceRadius_le (-B),hh]
  refine traceSum_local E hD hc he (traceBudget_nonneg ..) hh hu
    (by linarith only [hw,hh,hb]) hR hy.bounded (dependsOn_box_mono
      (Nat.floor_mono (by linarith only [hu] : h/64*exp F.t/2 ≤ h/64*exp F.t)) hy.support) ?_
  exact (hf.price _ hi).trans (mul_le_mul_of_nonneg_left
    (max_le (rpow_le_rpow_of_exponent_ge hd hz (by linarith only [hr.1]))
      (rpow_le_rpow_of_exponent_ge hd hz (by linarith only [hr.2]))) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
