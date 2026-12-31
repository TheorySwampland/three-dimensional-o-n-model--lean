module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform local aperture for either magnetic sensor. The pressure
and the wall loss use different powers of the smoothing scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)

variable {P : Pricing F.ν B} {d L U p : ℝ} {s : ℕ} {X : Observable}

structure Input (F : Frame) {B : ℝ} (P : Pricing F.ν B) (X : Observable)
    (s : ℕ) (p U C L : ℝ) : Prop where
  power : p ∈ Ico (0:ℝ) (9/4)
  degree : (s:ℝ) = 9/4+p
  positive : 0 < C
  rate : 0 < L
  ready : F.Ready P (U*F.ρ)
  bounded : IsBoundedObservable X
  localize : DependsOn X (box (Count.inner (exp F.t) (U*F.ρ)) : Set Site)
  price : ∀ u ∈ Icc (U*F.ρ) 1, prediction X (Count.inner (exp F.t) u) ≤ L * u^(-p)
  shifted : ∀ z, DependsOn (shift z X) (F.region z (U*F.ρ) : Set Site)
  estimate : ∀ {g : Point 2 → ℝ}, PositiveSource g B → ∀ (z : Site) {D : Finset Site},
    F.region z (U*F.ρ) ⊆ D →
      Price.Exponential D (F.site g) (F.ρ^s • shift z X) (expense (4*F.ρ)) C

theorem Input.remove (h : Input F P X s p U C L) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z (U*F.ρ)) (F.site f)
      (shift z X - F.mask (U*F.ρ) z f (shift z X))
      (1/F.ρ^s * expense (4*F.ρ) * expense (8*(U*F.ρ)) * (C+P.C)) := by
  let r := U*F.ρ
  let Y := shift z X
  let g := F.removed r z f
  have hr := h.ready
  have hρ := hr.smooth
  have hg := hf.removed F r z
  have hy : IsBoundedObservable (Y * F.decrement g) :=
    (h.bounded.translate z).mul (Frame.decrement_bounded hρ hg.toCompactSource)
  have hk := Frame.covers_removed hρ hr.large (hr.radius.trans hr.room) z f
  apply Paid.symm
  rw [show F.mask r z f Y - Y = Y * F.decrement g by
    rw [Frame.decrement_eq,mul_sub,mul_one]; rfl]
  apply Paid.direct hy (fun _ _ e => congrArg₂ (· * ·)
    (h.shifted z e) (hk.decrement_support hρ hg.toCompactSource e))
  intro D hd
  have ht := h.estimate hf z hd
  have hh := hr.segment le_rfl le_rfl hr.small
  have hu := P.field.window rfl hρ ⟨by linarith only [hr.positive],hr.small⟩
    (by linarith only [hh.large]) hh.local_size hf hg hk (hk.mono hd)
  refine ht.remove hu hy (by positivity) fun σ => ?_
  change |Y σ * (exp (-F.field g σ)-1)| ≤
    1/F.ρ^s * |F.ρ^s * Y σ| * |exp (-F.field g σ)-1|
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hρ s)]
  exact le_of_eq (by field_simp)

def opening (A U C : ℝ) := expense 4 * expense (8*U) * (C+A)

theorem Input.opening_pos (h : Input F P X s p U C L) : 0 < opening P.C U C := by
  have hu : 0 < U := pos_of_mul_pos_left h.ready.positive h.ready.smooth.le
  have hc := h.positive
  have ha := P.field.positive
  unfold opening expense
  positivity

theorem Input.seed (h : Input F P X s p U C L) (hu : U*F.ρ ≤ d)
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (shift z X - F.mask (U*F.ρ) z f (shift z X))
      (opening P.C U C * d^(9/4-p)) := by
  have h₀ := h.ready.smooth
  have ht : 0 < U := pos_of_mul_pos_left h.ready.positive h₀.le
  refine ((h.remove hf z).extend (F.region_mono z hu)).mono ?_
  have he : expense F.ρ * expense F.ρ / F.ρ^s = F.ρ^(9/4-p) := by
    unfold expense
    rw [← rpow_add h₀,← rpow_natCast,← rpow_sub h₀,h.degree]
    ring_nf
  have hs : expense (4*F.ρ) = expense 4 * expense F.ρ := mul_rpow (x := (4:ℝ)) (by norm_num) h₀.le
  have hv : expense (8*(U*F.ρ)) = expense (8*U)*expense F.ρ := by
    rw [← mul_assoc]
    exact mul_rpow (x := 8*U) (by positivity) h₀.le
  calc
    _ = opening P.C U C * F.ρ^(9/4-p) := by rw [hs,hv,← he]; unfold opening; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow h₀.le ((h.ready.radius.trans h.ready.room).trans hu)
        (sub_nonneg.mpr h.power.2.le)) h.opening_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
