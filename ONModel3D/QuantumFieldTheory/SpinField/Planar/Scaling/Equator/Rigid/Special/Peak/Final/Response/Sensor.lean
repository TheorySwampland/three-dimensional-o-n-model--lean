module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! On the finite graph left after clearing an insertion, retain the
unmasked magnetic probes together with the perturbing source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

structure Probe (F : Frame) {B : ℝ} (P : Pricing F.ν B) (U : Finset Site)
    (X : Observable) (K : ℝ) : Prop where
  bounded : IsBoundedObservable X
  localize : DependsOn X (U : Set Site)
  price : ∀ {D : Finset Site} {α : Site → ℝ} {Z : Observable} {r : ℝ},
    U ⊆ D → Exponential D α Z r P.C →
    (∀ {l z}, F.Ready P l → F.Covers (F.position z) D →
      Exponential D α (F.ρ^3 • F.point (F.position z)) (expense (2*F.ρ)) P.L) →
    ∀ Y : Observable, IsBoundedObservable Y → (∀ σ, |Y σ| ≤ |X σ| * Real.exp |Z σ|) →
      mean D α (fun σ => |Y σ|) ≤ K * P.C

theorem probe (h : F.Ready P r) (z : Site) :
    Probe F P (F.region z r) (F.point (F.position z)) (sensorPrice F (P.L+1)) := by
  refine ⟨point_bounded h.smooth _,Frame.point_support h.smooth (h.point_cover z),?_⟩
  intro D α Z s hu he hc Y hY hy
  have hp := h.smooth
  have hx := hc (z := z) h (fun w hw => hu (h.point_cover z w hw))
  have ht : 0 < expense (2*F.ρ) := hx.range.1
  have hs := he.range.1
  have hr := pow_pos hp 3
  refine (hx.mixed he hY (show 0 ≤ (F.ρ^3)⁻¹ * s⁻¹ by positivity) ?_).trans ?_
  · intro σ
    refine (hy σ).trans ?_
    have hv : |F.point (F.position z) σ| ≤ (F.ρ^3)⁻¹ *
        (expense (2*F.ρ) * exp (|(F.ρ^3 • F.point (F.position z)) σ| / expense (2*F.ρ))) := by
      rw [le_inv_mul_iff₀ hr]
      have hh := Price.linear_le ht ((F.ρ^3 • F.point (F.position z)) σ)
      simpa only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr] using hh
    have he' : exp |Z σ| ≤ exp (|Z σ| / s) :=
      exp_le_exp.mpr ((le_div_iff₀ hs).mpr (mul_le_of_le_one_right (abs_nonneg _) he.range.2))
    refine (mul_le_mul hv he' (exp_pos _).le (by positivity)).trans_eq ?_
    field_simp
  rw [mul_assoc _ (expense _) _,mul_assoc _ s⁻¹ _,mul_left_comm s⁻¹,
    inv_mul_cancel₀ hs.ne',mul_one,sensorPrice]
  have hL := P.sensor.positive
  have hC := lower he
  have ht' := hx.range.2
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
    (add_nonneg hL.le P.field.positive.le) ht').trans (by nlinarith)) (inv_pos.mpr hr).le

theorem pair_probe (h : F.Ready P r) (z w : Site) :
    Probe F P (F.region z r ∪ F.region w r) (F.point (F.position z) * F.point (F.position w))
      (sensorPrice F (P.L+1) * sensorPrice F (P.L+1)) := by
  have hz := Expansion.sensor h z
  have hw := Expansion.sensor h w
  refine ⟨hz.bounded.mul hw.bounded,fun _ _ e => congrArg₂ (· * ·)
    ((hz.support.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
    ((hw.support.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e),?_⟩
  intro D α Z s hu he hc Y hY hy
  have hp := h.smooth
  have hv := hc (z := z) h (fun q hq => hu (Finset.mem_union_left _ (h.point_cover z q hq)))
  have ht := hc (z := w) h (fun q hq => hu (Finset.mem_union_right _ (h.point_cover w q hq)))
  refine (triple_mean hv ht he hY (sq_nonneg (F.ρ^3)⁻¹) ?_).trans_eq ?_
  · intro σ
    refine (hy σ).trans_eq ?_
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,abs_mul,abs_of_pos (pow_pos hp 3)]
    field_simp
  unfold sensorPrice
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
