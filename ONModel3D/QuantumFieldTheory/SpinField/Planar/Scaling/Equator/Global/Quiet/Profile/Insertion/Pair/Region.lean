module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Mask
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric separation of two source windows suffices for the
constant bound. An intervening screen may supply a smaller factor
without changing either of the local prices. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical Filter NonGaussian MeasureTheory StatisticalMechanics Real Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid)

variable {F : Frame} {z : Site} {u v C M N : ℝ} {f : Point 2 → ℝ}
    {R d L : ℕ} {X Y : Observable}

structure Pairing (F : Frame) (f : Point 2 → ℝ) (z : Site) (u v C : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  smooth : 0 < F.ρ
  compact : CompactSource f
  nonneg : 0 ≤ f
  cov : ∀ {X Y : Observable} {M N : ℝ},
    Paid (F.region 0 u) (F.site f) X M → Paid (F.region z v) (F.site f) Y N →
    |F.covariance f X Y| ≤ C * M * N

theorem Pairing.joint (h : F.Pairing f z u v C)
    (hp : Paid (F.region 0 u) (F.site f) X M) (hq : Paid (F.region z v) (F.site f) Y N) :
    |F.mean f (X*Y)| ≤ (C+1)*M*N := by
  have ha := h.cov hp hq
  have hb : |F.mean f X * F.mean f Y| ≤ M*N := by
    rw [abs_mul]
    exact mul_le_mul (paid_mean h.free h.smooth h.compact h.nonneg hp)
      (paid_mean h.free h.smooth h.compact h.nonneg hq) (abs_nonneg _) hp.nonneg
  rw [show F.mean f (X*Y) = F.covariance f X Y + F.mean f X * F.mean f Y from
    (sub_add_cancel _ _).symm]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem origin_region (F : Frame) (u : ℝ) :
    F.region 0 u = box ⌈8*u*exp F.t⌉₊ := by
  ext x
  rw [region,F.moved_iff,position_zero,dist_zero_right,position_norm,
    div_mul_cancel₀ _ (exp_pos _).ne',mem_box_norm]

theorem outer_region (hd : (d:ℝ) + ⌈8*v*exp F.t⌉₊ < ‖F.position z‖ * exp F.t) :
    Disjoint (F.region z v) (box d) := by
  refine Finset.disjoint_left.mpr fun x hx he => ?_
  have ht := (F.moved_iff z x _).mp hx
  have hh := dist_triangle (F.position z) (F.position x) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (F.position z)] at hh
  have hl := mul_le_mul_of_nonneg_right hh (exp_pos F.t).le
  rw [add_mul,F.position_norm x,div_mul_cancel₀ _ (exp_pos _).ne'] at hl
  linarith only [hl,ht,mem_box_norm.mp he,hd]

theorem pairing_of_screen (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (h : 0 ≤ f)
    (hs : ∀ᶠ Ω : Finset Site in atTop, Shield.Screened Ω (F.site f) R d C)
    (hr : ⌈8*u*exp F.t⌉₊ ≤ R)
    (hd : (d:ℝ) + ⌈8*v*exp F.t⌉₊ < ‖F.position z‖ * exp F.t) :
    F.Pairing f z u v C := by
  refine ⟨hν,hρ,hf,h,fun hp hq => paid_covariance hν hρ hf h hs ?_ (outer_region hd) hp hq⟩
  rw [origin_region]
  exact Critical.Cut.box_subset hr

theorem pairing (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : CompactSource f) (h : 0 ≤ f) (hs : Shield.Separation C L)
    (hl : (L:ℝ) ≤ u*exp F.t) (hu : 1 ≤ u*exp F.t)
    (hz : 10000000*u ≤ ‖F.position z‖) : F.Pairing f z u u C := by
  let R := ⌈8*u*exp F.t⌉₊
  have hr : L ≤ R := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (by linarith only [hu,hl] : (L:ℝ) ≤ 8*u*exp F.t).trans (Nat.le_ceil _)
  have hb : (R:ℝ) < 8*u*exp F.t+1 := Nat.ceil_lt_add_one (by linarith only [hu])
  refine pairing_of_screen hν hρ hf h
    (hs.screen R hr (1024^2*R) le_rfl _ (site_nonneg hρ h)) le_rfl ?_
  change ((1024^2 * R : ℕ):ℝ) + R < _
  push_cast
  linarith only [hu,hb,mul_le_mul_of_nonneg_right hz (exp_pos F.t).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
