module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Move the derivative to a displacement of the central
spin. The cancellation of the inverse smoothing length
gives the extra inverse wall power. -/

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

def radius (F : Frame) := ⌈4*F.ρ*exp F.t⌉₊

theorem covers (h : 1 ≤ F.ρ*exp F.t) (hx : ‖x‖ ≤ F.ρ) (z : Site) :
    F.Covers (x+F.position z) (move z (box (radius F))) := by
  intro a ha
  rw [Frame.moved_iff]
  have hh := dist_triangle (F.position a) (x+F.position z) (F.position z)
  rw [dist_eq_norm (x+F.position z),add_sub_cancel_right] at hh
  refine le_trans ?_ (Nat.le_ceil _)
  have he : exp (-F.t)*exp F.t = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith only [mul_le_mul_of_nonneg_right hh (exp_pos F.t).le,
    mul_le_mul_of_nonneg_right ha (exp_pos F.t).le,
    mul_le_mul_of_nonneg_right hx (exp_pos F.t).le,h,he]

theorem covers_origin (h : 1 ≤ F.ρ*exp F.t) (hx : ‖x‖ ≤ F.ρ) :
    F.Covers x (box (radius F)) := by
  refine Frame.covers_box (le_trans ?_ (Nat.le_ceil _))
  have he : exp (-F.t)*exp F.t = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  linarith only [mul_le_mul_of_nonneg_right hx (exp_pos F.t).le,h,he]

theorem gap (hρ : 0 < F.ρ) (hd : F.Covers x D) (i : Fin 3) (hK : 0 ≤ K)
    (he : ∀ z ∈ D, prediction (shift z (spin 0)-spin 0) n ≤ K) :
    prediction (derivative F x i) n ≤ F.ρ⁻¹ * size i * K / amp F.ν F.t := by
  let g := fun z => fraction F x i z • (shift z (spin 0)-spin 0)
  have h₀ : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have hg (z : Site) : IsBoundedObservable (g z) :=
    ((h₀.translate z).sub h₀).smul _
  rw [difference_sum hρ hd,prediction_smul,abs_of_pos (inv_pos.mpr (amp_pos ..)),div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((prediction_finsetSum_le n g hg D).trans ?_)
    (inv_nonneg.mpr (amp_pos ..).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fraction_cost hρ hd i) hK)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  unfold g
  rw [prediction_smul]
  exact mul_le_mul_of_nonneg_left (he z hz) (abs_nonneg _)

structure Walls (ν : State) (N L : ℝ) : Prop where
  large : 640 ≤ N
  positive : 0 < L
  price : ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → 0 < F.ρ → 1 ≤ F.ρ*exp F.t →
    ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → N*F.ρ ≤ u →
    radius F ≤ Count.inner (exp F.t) u ∧
      ∀ x, ‖x‖ ≤ F.ρ → ∀ i, prediction (derivative F x i) (Count.inner (exp F.t) u) ≤
        L * size i * u^(-(7/4:ℝ))

theorem walls (hν : IsFreeBoundaryState betaChi ν) : ∃ N L : ℝ, Walls ν N L := by
  obtain ⟨T⟩ := rate hν
  obtain ⟨B,hB,c,hc,h⟩ := Count.spin_step hν
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  let L := T.K * 64^(3/4:ℝ)
  have hL : 0 < L := mul_pos T.positive (by positivity)
  refine ⟨640*(c:ℝ),B*640*L,by linarith only [hc'],by positivity,?_⟩
  intro F hF ht hρ hr u hu hs
  subst ν
  let l := radius F
  let n := Count.inner (exp F.t) u
  have hp := exp_pos F.t
  have hh : 640*F.ρ ≤ u := by linarith only [hs,mul_le_mul_of_nonneg_right hc' hρ.le]
  have hm : 128 ≤ u*exp F.t := by linarith only [hr,mul_le_mul_of_nonneg_right hh hp.le]
  have h₁ : (l:ℝ) ≤ 5*F.ρ*exp F.t :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*F.ρ*exp F.t)).le.trans (by linarith only [hr])
  have h₂ : u*exp F.t ≤ 128*(n:ℝ) := (Count.inner_bounds hm).2.2
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Count.inner_bounds hm).1
  have h₃ : c*l ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg c),
      mul_le_mul_of_nonneg_right hs hp.le]
  have h₄ : (l:ℝ)/n ≤ 640*(F.ρ/u) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hn hu.1]
    linarith only [mul_le_mul_of_nonneg_right h₁ hu.1.le,mul_le_mul_of_nonneg_right h₂ hρ.le]
  have hl : 1 ≤ l := Nat.ceil_pos.mpr (by positivity : 0 < 4*F.ρ*exp F.t)
  refine ⟨(Nat.le_mul_of_pos_left _ hc).trans h₃,?_⟩
  intro x hx i
  have hu' := hu.1
  have hi := size_pos i
  have ha := leg_pos hν n
  have he := amp_pos F.ν F.t
  have hk : leg F.ν n / amp F.ν F.t ≤ L * u^(-(3/4:ℝ)) := T.inner_leg ht hu hm
  refine (gap hρ (covers_origin hr hx) i
    (by positivity : 0 ≤ B * ((l:ℝ)/n) * leg F.ν n) (fun z hz => h hl hz h₃ 0)).trans ?_
  calc
    _ = F.ρ⁻¹ * size i * B * ((l:ℝ)/n) * (leg F.ν n / amp F.ν F.t) := by ring
    _ ≤ F.ρ⁻¹ * size i * B * (640*(F.ρ/u)) * (L * u^(-(3/4:ℝ))) := by gcongr
    _ = _ := by
      rw [show -(7/4:ℝ) = -(3/4:ℝ) - 1 by norm_num,Real.rpow_sub hu',Real.rpow_one]
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end
