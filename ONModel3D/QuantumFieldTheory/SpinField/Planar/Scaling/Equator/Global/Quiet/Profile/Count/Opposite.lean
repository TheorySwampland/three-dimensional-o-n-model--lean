module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Ring

/-! A scalar at the center and a magnetic leg on the annulus can be
read with arbitrary signed coefficients. Their absolute sum is only
charged after the one-leg estimate reaches the target wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open Critical NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Selection.Observation.Estimate.Single (spin gain gain_le_one)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : State} {r R : ℕ} {X : Observable}

theorem opposite_support (hs : DependsOn X (box r : Set Site)) (w : Site → ℝ) (i : Fin 2) :
    DependsOn (opposite r w X i) (box (4096*r) : Set Site) := by
  intro σ τ he
  rw [opposite,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hv : -z ∈ box (4096*r) := by
    rw [mem_box_norm,norm_neg]
    exact (mem_box_norm.mp (mem_annulus.mp hz).1).trans (Nat.cast_le.mpr (by omega))
  have hx : shift (-z) (spin i) σ = shift (-z) (spin i) τ := by
    change (σ (-z+0)).val i = (τ (-z+0)).val i
    rw [add_zero,he _ hv]
  rw [Pi.smul_apply,Pi.smul_apply,Pi.mul_apply,Pi.mul_apply,hx,
    dependsOn_box_mono (by omega : r ≤ 4096*r) hs he]

theorem opposite_error (r : ℕ) (w g : Site → ℝ) (X : Observable) (i : Fin 2) (a : ℝ) :
    opposite r (w - a • g) X i = opposite r w X i - a • opposite r g X i := by
  rw [opposite,opposite,opposite,Finset.smul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_smul,smul_smul]

theorem Estimate.opposite_price (E : Estimate ν) (w : Site → ℝ) (hr : 1 ≤ r)
    (hR : E.c*(4096*r) ≤ R) (hx : IsScalarProbe X) (hs : DependsOn X (box r : Set Site))
    (i : Fin 2) :
    prediction (opposite r w X i) R ≤ E.B * (1+E.B) * charge r w X * leg ν R := by
  let b := beta ν (layer r w X)
  have hE := E.positive
  have hl : 4096*r ≤ R := (Nat.le_mul_of_pos_left _ (by have := E.size; omega)).trans hR
  have hg : gain E.α (4096*r) R ≤ 1 := gain_le_one E.test.gain (by omega) hl
  have hc := charge_nonneg r w X
  have hk := (leg_pos E.test.free R).le
  have he := (E.exchange w hr hR hx hs i).trans
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hE.le hc) hk) hg)
  have hm : prediction (b • spin i) R ≤ E.B * charge r w X * (E.B * leg ν R) := by
    rw [prediction_smul]
    exact mul_le_mul (E.direct w hr hx hs).bound (E.predict R (by omega) i)
      (prediction_nonneg ..) (mul_nonneg hE.le hc)
  have hi : IsBoundedObservable (b • spin i) := (coordinate_bounded 0 i).smul _
  have hu := prediction_add_le ((opposite_bounded hx.bounded r w i).sub hi) hi R
  rw [sub_add_cancel] at hu
  exact hu.trans ((add_le_add he hm).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
