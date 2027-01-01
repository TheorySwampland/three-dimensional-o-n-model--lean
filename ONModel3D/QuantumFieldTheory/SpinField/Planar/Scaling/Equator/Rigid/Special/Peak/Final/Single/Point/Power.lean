module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Point.Entry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute moments at the smoothing radius apply without separation. In particular a collision of two sensor boxes costs at most the inverse square of the smoothing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics

namespace Points

open Pressure (Power)

def price (C ρ : ℝ) (n : ℕ) := (64/ρ)^n*n.factorial*C

theorem price_nonneg (hC : 0 ≤ C) (hr : 0 < r) (n : ℕ) : 0 ≤ price C r n := by
  unfold price
  positivity

private theorem envelope (hr : 0 < r) (hs : 4*r ≤ 1) (n : ℕ) (x : ℝ) :
    |x|^n ≤ (64/r)^n*n.factorial*exp (2/expense (4*r) * |r^3*x|) := by
  let A := 2/expense (4*r) * |r^3*x|
  have he : expense (4*r) ≤ (4*r)^2 :=
    (rpow_le_rpow_of_exponent_ge (by positivity) hs
      (show ((2:ℕ):ℝ) ≤ 9/4 by norm_num)).trans_eq (rpow_natCast _ _)
  have hp : 0 < expense (4*r) := by unfold expense; positivity
  have hi : 0 ≤ A := by unfold A; positivity
  have hh : |x| ≤ 64/r*A := by
    unfold A
    rw [abs_mul,abs_of_pos (by positivity : 0 < r^3)]
    rw [div_mul_eq_mul_div (2:ℝ),← mul_div_assoc,le_div_iff₀ hp]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right he (abs_nonneg x),mul_nonneg
      (sq_nonneg r) (abs_nonneg x)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh n).trans ?_
  rw [mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm (n.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (pow_div_factorial_le_exp A hi n)

variable (h : Points F P C)

include h

theorem exponential (hf : PositiveSource f B) (hi : cell F x ⊆ I) :
    Price.Exponential I (F.site f) (F.ρ^3 • F.point x) (expense (4*F.ρ)) C := by
  obtain ⟨m,hc,hm⟩ := h.value
  have he := hc.window rfl h.ready.smooth h.size h.ready.large hm hf (h.offset x)
    (z := siteAt F x) (D := I) (by rw [sub_add_cancel]; exact fun w hw => hi (h.covers x w hw))
  rwa [sub_add_cancel] at he

theorem power (x : Point 2) (n : ℕ) :
    Power F B (cell F x) (F.point x) n (price C F.ρ n) := by
  have hρ := h.ready.smooth
  have hx := Source.Insertion.point_bounded hρ x
  refine ⟨hx,Frame.point_support hρ (h.covers x),?_⟩
  intro f hf D hd
  have he := h.exponential hf hd
  let R := (64/F.ρ)^n*n.factorial
  refine (Price.mean_mono D (F.site f) (Power.bounded_pow hx n)
    ((Price.envelope_bounded he.bounded _).smul R)
    (fun σ => envelope hρ h.size n (F.point x σ))).trans ?_
  rw [Price.mean_smul]
  exact mul_le_mul_of_nonneg_left he.bound (by unfold R; positivity)

theorem pair_direct (hf : PositiveSource f B) (x y : Point 2) :
    |F.mean f (F.point x * F.point y)| ≤ price C F.ρ 2 + price C F.ρ 2 := by
  have hx := h.power x 2
  have hy := h.power y 2
  refine Frame.paid_mean P.free h.ready.smooth hf.toCompactSource hf.nonneg
    (I := cell F x ∪ cell F y) (Paid.direct (hx.bounded.mul hy.bounded)
      (fun _ _ e => congrArg₂ (· * ·)
        ((hx.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
        ((hy.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e)) ?_)
  intro D hd
  have hh := Power.bounded_pow hx.bounded 2
  have he := Power.bounded_pow hy.bounded 2
  refine (Price.mean_mono D _ (hx.bounded.mul hy.bounded).abs (hh.add he) ?_).trans ?_
  · intro σ
    change |F.point x σ * F.point y σ| ≤ |F.point x σ|^2 + |F.point y σ|^2
    rw [abs_mul]
    nlinarith only [sq_nonneg (|F.point x σ|-|F.point y σ|),
      mul_nonneg (abs_nonneg (F.point x σ)) (abs_nonneg (F.point y σ))]
  rw [Price.mean_add D _ hh he]
  exact add_le_add (hx.bound hf _ (Finset.subset_union_left.trans hd))
    (hy.bound hf _ (Finset.subset_union_right.trans hd))

end Points

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
