module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two original observations to their masks before subtracting the vacuum. Only products of projected prices are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue

variable {X' Y' : Observable} {s : ℝ}

theorem perturb (h : F.Pairing f z u u D)
    (hx : Paid (F.region 0 u) (F.site f) X' P)
    (hy : Paid (F.region z u) (F.site f) Y' P)
    (hx' : Paid (F.region 0 u) (F.site f) (X-X') K)
    (hy' : Paid (F.region z u) (F.site f) (Y-Y') K) :
    |F.mean f (X*Y) - F.mean f (X'*Y')| ≤ (D+1)*K*(K+2*P) := by
  have hx₀ := hx'.apply hx
  have hy₀ := hy'.apply hy
  have hw := Frame.covered_weight h.smooth h.compact
  have h₁ := h.joint hx' hy₀
  have h₂ := h.joint hx hy'
  rw [sub_mul,Source.Insertion.mean_sub (X := X*Y) (Y := X'*Y) hw (hx₀.bounded.mul hy₀.bounded)
    (hx.bounded.mul hy₀.bounded)] at h₁
  rw [mul_sub,Source.Insertion.mean_sub (X := X'*Y) (Y := X'*Y') hw (hx.bounded.mul hy₀.bounded)
    (hx.bounded.mul hy.bounded)] at h₂
  exact (abs_sub_le _ (F.mean f (X'*Y)) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem loss (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hr : 1 ≤ r) (ha : 0 < a) (hδ : δ ≤ 1/20) (hδ' : 0 < δ) :
    let P := a*r^(-3+2*δ)
    let b := A*r^(-(17/4:ℝ))
    let U := K*H*a*b*r^δ
    (D+1)*U*(U+2*(E*P)) ≤ (D+1)*K*(K+2*E)*A^2*a^2*H^2*r^(-7-δ) := by
  intro P b U
  have hh := zero_lt_one.trans_le hH
  have he := zero_lt_one.trans_le hA
  have hr' := zero_lt_one.trans_le hr
  have hm : U ≤ K*H*A*P := by
    have hp := rpow_le_rpow_of_exponent_le hr (show -(17/4:ℝ)+δ ≤ -3+2*δ by linarith only [hδ'])
    rw [rpow_add hr'] at hp
    unfold U b P
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp
      (show 0 ≤ K*H*A*a by positivity)).trans_eq ?_)
    · exact le_of_eq (by ring)
    ring
  have hp : 0 ≤ P := by unfold P; positivity
  have hu : 0 ≤ U := by unfold U b; positivity
  have hv : U+2*(E*P) ≤ (K+2*E)*H*A*P := by
    have hw := le_mul_of_one_le_left (show 0 ≤ 2*(E*P) by positivity)
      (one_le_mul_of_one_le_of_one_le hH hA)
    exact (add_le_add hm hw).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (D+1)*U)).trans ?_
  have hw := rpow_le_rpow_of_exponent_le hr
    (show -(17/4:ℝ)+δ+(-3+2*δ) ≤ -7-δ by linarith only [hδ])
  rw [rpow_add hr',rpow_add hr' (-(17/4:ℝ))] at hw
  have hq := mul_le_mul_of_nonneg_left hw (show 0 ≤ (D+1)*K*(K+2*E)*A^2*a^2*H^2 by positivity)
  unfold U b P
  refine le_trans ?_ hq
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
