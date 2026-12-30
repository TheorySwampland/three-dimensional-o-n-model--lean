module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Trajectory
import Mathlib.Tactic.Linarith

/-! The mesh comparison applies on every wall in a shortened interval,
including the comparison of two independently chosen mesh readings
with the tensor at that wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Filter NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate
open Discrete (Raw vector signal signal_nonneg report_power_le)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Template Table)

variable {ν : Grid.Law} {U : ℝ → Raw} {W : Template (signal U)} {g : Control}
    {α κ ξ t₀ K β T : ℝ} {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {A : ℝ → ℝ → ℝ → Observable}

theorem mesh_price (h : Table U W α κ ξ t₀ K) (hi : Discrete.Change.Interval U α κ ξ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ≥ (0:ℝ), |x-t| ≤ t^ξ →
      Discrete.price (U t - U x) x ≤ exp (-(t^ξ)) := by
  obtain ⟨ε,hε,h₁⟩ := hi 1 one_pos
  filter_upwards [h₁,report_power_le (reportScale_bound h.alpha h.kappa) hε h.room 1]
    with t ht he x hx hxt
  rw [rpow_one] at he
  exact (Discrete.Change.divergence_price _ hx).trans
    ((ht x (by rwa [one_mul])).trans he)

theorem Family.common (f : Family g ν Y O (fun t => vector (spacing t) (U t)) (signal U) t₀ β T A)
    (hν : IsFreeBoundaryState betaChi ν) (h : Table U W α κ ξ t₀ K)
    (hi : Discrete.Change.Interval U α κ ξ) (hβ : β+β < ξ) :
    ∃ S ≥ T, ∀ L R, S ≤ L → (∀ z ∈ Icc L R, Y z ∈ O) →
      ∀ t, g.span/g.c ≤ t-L → g.span/g.c ≤ R-t →
      ∀ d ≥ (0:ℝ), 12*d ≤ g.c * scale β L R t → ∀ x, |x-t| ≤ 2*d →
        Common ν (vector (spacing x) (U x)) x (g.allowance (K+2)) d (inUnit x t (A L R t)) := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (mesh_price h hi)
  refine ⟨max T (max t₀ b),le_max_left ..,?_⟩
  intro L R hL hY t hl hu d hd hM x hx
  obtain ⟨hT,hL₀,hb'⟩ := And.intro (max_le_iff.mp hL).1 (max_le_iff.mp (max_le_iff.mp hL).2)
  have h₀ := (div_pos g.span_pos g.rate).le
  have htl := sub_nonneg.mp (h₀.trans hl)
  have htu := sub_nonneg.mp (h₀.trans hu)
  have ht₁ := f.access.start.trans (hT.trans htl)
  have hm : 0 ≤ scale β L R t := le_min (rpow_nonneg (zero_le_one.trans ht₁) _)
    (le_min (sub_nonneg.mpr htl) (sub_nonneg.mpr htu))
  have hm' := hM.trans (mul_le_of_le_one_left hm (g.rate_le ⟨g.rate,le_rfl⟩))
  have hw : 12*d ≤ t^ξ := hm'.trans ((min_le_left ..).trans (rpow_le_rpow_of_exponent_le ht₁ hβ.le))
  have hx' : x-t ∈ Icc (-scale β L R t) (scale β L R t) :=
    abs_le.mp (hx.trans (by linarith only [hd,hm']))
  have hxL := (step_time hx').1
  rw [sub_add_cancel] at hxL
  have ha : Peak.amplitude (signal U) t₀ β g.c L R t ≤ K+2 := by
    unfold Peak.amplitude Peak.sigma
    linarith only [Selection.Speed.exponential_le g.rate.le (fun s _ => signal_nonneg U s) h.cap t,
      Selection.Speed.error_le_one (zero_le_one.trans ht₁) β,boundary_le_one g.rate.le htl htu]
  have hK := (signal_nonneg U t₀).trans (h.cap _ le_rfl)
  refine on_wall hν (h.bounded t (hL₀.trans htl)) (h.bounded x (hL₀.trans hxL))
    (f.primitive L R hT hY t hl hu _ ⟨g.rate,le_rfl⟩) (add_nonneg hK zero_le_two) ha hd hM hx ?_
  exact (hb t (hb'.trans htl) x ((zero_le_one.trans f.access.start).trans (hT.trans hxL))
    (hx.trans (by linarith only [hd,hw]))).trans (exp_le_exp.mpr (by linarith only [hd,hw]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
