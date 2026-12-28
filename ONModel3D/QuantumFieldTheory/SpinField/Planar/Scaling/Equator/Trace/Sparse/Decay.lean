module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Charge
import Mathlib.Tactic.Linarith

/-! # Improved decay for a fixed local derivative in the reflection space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

private theorem damped {a b : ℕ → ℝ} {B : ℝ} (ha : ∀ d, 0 ≤ a d)
    (hu : ∀ d, 0 < d → a d ≤ B) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ d, 0 < d → a d ≤ b d + a (2*d) / 2) :
    Tendsto a atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hb.eventually_lt_const
    (show 0 < ε/4 by positivity)).and (eventually_gt_atTop 0))
  let S := a '' Set.Ici N
  have hs : S.Nonempty := ⟨_,N,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hu' : BddAbove S := ⟨B,by
    rintro _ ⟨d,hd,rfl⟩
    exact hu d (hN d hd).2⟩
  have hm (d : ℕ) (hd : N ≤ d) : a d ≤ sSup S := le_csSup hu' ⟨d,hd,rfl⟩
  have he : sSup S ≤ ε/4 + sSup S / 2 := by
    refine csSup_le hs ?_
    rintro _ ⟨d,hd,rfl⟩
    have hh : N ≤ d := hd
    exact (h d (hN d hh).2).trans (add_le_add (hN d hh).1.le
      (div_le_div_of_nonneg_right (hm _ (by omega : N ≤ 2*d)) (by norm_num)))
  filter_upwards [eventually_ge_atTop N] with d hd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ha _)]
  linarith [hm d hd]

theorem slope_zero (hν : IsFreeBoundaryState betaChi ν) (hx : Localized X) (i : Fin 3) :
    Tendsto (fun d => slope ν d i X) atTop (𝓝 0) := by
  let f := fun d => size ν (gap d) X^2
  have h₁ : Antitone f := fun m n h => pow_le_pow_left₀ (size_nonneg ..)
    (size_anti hν hx (Nat.mul_le_mul_left _ h)) _
  have h₂ : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨d,rfl⟩; exact sq_nonneg _⟩
  have ht := tendsto_atTop_ciInf h₁ h₂
  have h₂d : Tendsto (fun d : ℕ => 2*d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_mul_of_pos_left d (by norm_num)) tendsto_id
  have hb : Tendsto (fun d => 2 * (f d - f (2*d))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,mul_zero] using (ht.sub (ht.comp h₂d)).const_mul 2
  have ha : Tendsto (fun d => slope ν d i X ^ 2) atTop (𝓝 0) := by
    refine damped (B := f 0) (fun _ => sq_nonneg _) (fun d hd => ?_) hb (fun d hd => ?_)
    · exact (pow_le_pow_left₀ (slope_nonneg ..) (gradient hν hx i hd) 2).trans
        (h₁ (Nat.zero_le d))
    simpa only [fee,size_sq hν hx,sub_self,mul_zero,add_zero,f] using slope_sq hν hx hx i hd
  simpa only [Real.sqrt_zero,Real.sqrt_sq (slope_nonneg ..)] using ha.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
