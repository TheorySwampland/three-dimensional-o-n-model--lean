module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Post the physical scalar divided by its measured amplitude,
and the smoothed point. A comparison may retain a larger scalar
hole while replacing the point at the comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (Frame Pricing Rate)
open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Price (Hole)
open Source.Insertion (point_bounded)

variable {F : Frame} {a l r v d B C q x : ℝ} {P : Pricing F.ν B}
    {T : Rate F.ν} {Y : Observable}

def bulk (F : Frame) (a v : ℝ) (z : Site) : Family :=
  fun f => F.mask v z f (shift z (a⁻¹ • F.A))

def spin (F : Frame) (r : ℝ) (z : Site) : Family :=
  fun f => F.mask r z f (shift z (F.point 0))

def corrected (F : Frame) (a v r : ℝ) (z : Site) (ω : Point 2 → ℝ) : Family :=
  fun f => bulk F a v z f - (F.correction v z ω/a * f (F.position z)) • spin F r z f

def actual (F : Frame) (a v : ℝ) (z : Site) (ω : Point 2 → ℝ) : Family :=
  fun f => Cloud.leg F a v z f ω

theorem actual_eq (F : Frame) (a v : ℝ) (z : Site) (ω f : Point 2 → ℝ) :
    actual F a v z ω f = bulk F a v z f -
      (F.correction v z ω/a * f (F.position z)) • F.point (F.position z) := by
  rw [actual,Cloud.leg,Frame.insert_mask,smul_sub,smul_smul,← Frame.mask_smul,
    div_eq_inv_mul,mul_assoc]
  rfl

def bill (F : Frame) {B : ℝ} (P : Pricing F.ν B) (r : ℝ) (X : Observable) :=
  P.A * prediction X (Count.inner (exp F.t) r)

theorem post (h : F.Ready P r) (hd : r ≤ d) (hx : IsBoundedObservable Y)
    (hs : DependsOn Y (box (Count.inner (exp F.t) r) : Set Site)) (z : Site) :
    Posted F P d z (fun f => F.mask r z f (shift z Y)) (bill F P r Y) := by
  obtain ⟨hl,hq⟩ := (h.segment le_rfl le_rfl h.small).fits le_rfl z hx hs
  exact ⟨r,hd,h,.cut ⟨z,_,Y,hl,hx,hs⟩ hq⟩

theorem post_spin (h : F.Ready P r) (hd : r ≤ d) (z : Site) :
    Posted F P d z (spin F r z) (bill F P r (F.point 0)) :=
  post h hd (point_bounded h.smooth _) (Frame.point_support h.smooth (h.point ⟨h.room,le_rfl⟩).1) z

theorem post_bulk (h : F.Ready P v) (hd : v ≤ d) (hp : F.Transition T v v C a q x) (z : Site) :
    Posted F P d z (bulk F a v z) (bill F P v (a⁻¹ • F.A)) :=
  post h hd (hp.prepared.scalar.bounded.smul _) (fun _ _ e =>
    congrArg (a⁻¹ * ·) (hp.prepared.inner_scalar e)) z

theorem bill_bulk (h : F.Ready P v) (hp : F.Transition T v v C a q x) (ha : 0 < a)
    (hr : 0 < r) (hv : r ≤ v) :
    bill F P v (a⁻¹ • F.A) ≤ P.A * (64^4*C) * r^(-(7:ℝ)) := by
  have hv' := h.positive
  have hm : v ≤ 1 := by linarith only [h.small]
  have hC := hp.cost
  have hi := hp.prepared.price
  rw [bill,prediction_smul,abs_of_pos (inv_pos.mpr ha),mul_assoc P.A]
  refine mul_le_mul_of_nonneg_left ?_ P.wall.pos.le
  have hh : prediction F.A (Count.inner (exp F.t) v) ≤ 64^4*C*a*v^(-q)/v^3 := by
    rw [le_div_iff₀ (pow_pos hv' _),mul_comm]
    exact hi
  have ht : v^(-q) / v^3 ≤ r^(-(7:ℝ)) := by
    rw [← rpow_natCast,← rpow_sub hv']
    exact (rpow_le_rpow_of_exponent_ge hv' hm
      (by push_cast; linarith only [hp.power.2] : -(7:ℝ) ≤ -q - ((3:ℕ):ℝ))).trans
      (rpow_le_rpow_of_nonpos hr hv (by norm_num))
  exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr ha).le).trans
    ((le_of_eq (by field_simp : a⁻¹ * (64^4*C*a*v^(-q)/v^3) = 64^4*C*(v^(-q)/v^3))).trans
      (mul_le_mul_of_nonneg_left ht (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
