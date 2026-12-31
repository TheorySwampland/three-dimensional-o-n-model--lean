module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Sum.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation of the signed first moment with one geometric
factor. The inner cutoff is arbitrary and need not be a dyadic
fraction of the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Stress.Fixed.Construction.Mesh.Grid.Cube (sites direction_unit)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation signedPermutation_isometry)

variable {F : Frame} {r d u v L A K p : ℝ} {n : ℕ} {W X : Site → ℝ}

theorem RadialWindow.series (h : F.RadialWindow n r d W) (hr : 0 < r) (hd : r ≤ d)
    (hR : 128 ≤ r*exp F.t) (hK : 0 ≤ K) (hp : 0 < p) (i : Fin 3)
    (ht : ∀ u ∈ Icc r d, ∀ w, F.Radial u w →
      |∑ z ∈ Count.annulus (Count.inner (exp F.t) u), F.ringMoment w i z * X z| ≤ K*u^p) :
    |∑ z ∈ box n, F.ringMoment W i z * X z| ≤ K * dyadicCost p * d^p := by
  have h₀ : F.partialRing n W X i r = ∑ z ∈ box n, F.ringMoment W i z * X z := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : W z = 0
    · simp [ringMoment,hz]
    · rw [ite_eq_left (h.support z hz).2.1]
  have h₁ : F.partialRing n W X i d = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : W z = 0
    · simp [ringMoment,hz]
    · rw [ite_eq_right (not_lt.mpr (h.support z hz).2.2)]
  rw [← h₀,← sub_zero (F.partialRing n W X i r),← h₁]
  refine dyadic hr hd hp hK _ ?_
  intro u v hu huv hv hh
  rw [h.partial _ _ (hR.trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)) huv hh]
  exact (ht u ⟨hu,huv.trans hv⟩ _ (h.slice hh)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (hr.le.trans hu) huv hp.le) hK)

theorem radial_cut (F : Frame) (hr : 0 < r) (hd : 0 < d) (hL : d ≤ L) :
    F.RadialWindow (F.extent L) r (4*d)
      (fun z => cut d (F.position z) * (1-cut r (F.position z))) := by
  constructor
  · intro z hz
    have h₁ : r < ‖F.position z‖ := by
      by_contra! he
      exact hz (by rw [cut_one hr he,sub_self,mul_zero])
    have h₂ : ‖F.position z‖ < 4*d := by
      by_contra! he
      exact hz (by rw [cut_zero hd he,zero_mul])
    refine ⟨Current.Lattice.Sector.box_real.mpr ?_,h₁,h₂.le⟩
    rw [position_norm,div_lt_iff₀ (exp_pos _)] at h₂
    exact h₂.le.trans ((by linarith only [mul_le_mul_of_nonneg_right hL (exp_pos F.t).le,
                                          mul_pos hd (exp_pos F.t)] : 4*d*exp F.t ≤ 8*(L*exp F.t)).trans (Nat.le_ceil _))
  · intro z
    have hu := cut_mem r (F.position z)
    have hv := cut_mem d (F.position z)
    rw [abs_of_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr hu.2))]
    exact (mul_le_of_le_one_right hv.1 (sub_le_self _ hu.1)).trans hv.2
  · intro perm a z
    simp only [cut,QFTInfra.Foundation.radius,Rigid.Special.Source.Flux.square_cubic]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
