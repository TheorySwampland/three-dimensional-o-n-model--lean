module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change the exterior field after charging both insertions. The
charge of the product and the two endpoint means are all compared
through one and the same wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Stress.Fixed.Gap.Report (unit unit_pos)
open StatisticalMechanics
open scoped Topology
open Equator.Quiet.Profile.Price (Paid)
open Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open scoped Classical

variable {F : Frame} {A R b B C d ε K M : ℝ} {f g : Point 2 → ℝ} {m n : ℕ} {z : Site}
    {X Y : Observable}

theorem change (a : Placement F A R b C m f) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (hg : PositiveSource g B) (h : f ≤ g)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (he : ∀ y, ‖y‖ ≤ 6*R*A → g y = f y)
    (hp : Shield.Packing K n) (hl : n ≤ ⌈8*d*exp F.t⌉₊)
    (hd : 0 < d) (hu : 10^6*d ≤ 1) (ht : 10^6 ≤ exp F.t)
    (hz : ‖F.position z‖ + 1 ≤ A) (hw : 1 ≤ d*exp F.t)
    (hz' : 10^7*d ≤ ‖F.position z‖)
    (hx : Paid (F.region 0 d) (F.site f) X M) (hy : Paid (F.region z d) (F.site f) Y M)
    (hx' : Paid (F.region 0 d) (F.site g) X M) :
    |F.covariance g X Y - F.covariance f X Y| ≤ C/R^m * ((K+2)*M^2) := by
  obtain ⟨k,j,hk,hj,hS⟩ := a.placed
  have hh : ∀ y, ‖y‖ ≤ j / exp F.t + (F.ρ + exp (-F.t)) → g y = f y :=
    fun y h' => he y (by linarith only [h',a.fine,(div_le_iff₀ (exp_pos F.t)).mpr hj,
      one_le_mul_of_one_le_of_one_le hR hA])
  have cmp {I : Finset Site} {Z : Observable} {D : ℝ}
      (hi : I ⊆ box k) (hz : Paid I (F.site f) Z D) :
      |F.mean g Z - F.mean f Z| ≤ C/R^m * D :=
    Frame.paid_change_source hν a.smooth hf.toCompactSource hg.toCompactSource hf.nonneg h
      hS hi hz hh
  have hI : F.region 0 d ⊆ box ⌈8*d*exp F.t⌉₊ := (Frame.origin_region ..).subset
  have hs := enclosed hd hu ht hA hk hz
  have h₀ := cmp hs (hp.mul hl (Frame.site_nonneg a.smooth hf.nonneg)
    hI (apart hd hw hz') hx hy)
  have h₁ := cmp (hI.trans ((Critical.Cut.box_subset (by omega :
    ⌈8*d*exp F.t⌉₊ ≤ 8192*⌈8*d*exp F.t⌉₊)).trans (Finset.subset_union_left.trans hs))) hx
  have h₂ := cmp (Finset.subset_union_right.trans hs) hy
  have ha := Frame.paid_mean hν a.smooth hg.toCompactSource hg.nonneg hx'
  have hb := Frame.paid_mean hν a.smooth hf.toCompactSource hf.nonneg hy
  rw [Frame.covariance,Frame.covariance]
  rw [show F.mean g (X*Y) - F.mean g X * F.mean g Y -
      (F.mean f (X*Y)-F.mean f X * F.mean f Y) =
      F.mean g (X*Y) - F.mean f (X*Y) - (F.mean g X * (F.mean g Y-F.mean f Y) +
        (F.mean g X-F.mean f X) * F.mean f Y) by ring]
  have h₃ := add_le_add (mul_le_mul ha h₂ (abs_nonneg _) hx.nonneg)
    (mul_le_mul h₁ hb (abs_nonneg _) ((abs_nonneg _).trans h₁))
  rw [← abs_mul,← abs_mul] at h₃
  refine (abs_sub ..).trans ((add_le_add h₀ ((abs_add_le ..).trans h₃)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
