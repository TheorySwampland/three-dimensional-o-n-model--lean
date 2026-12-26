module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Highest.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Cap
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair

/-! The local label is normalized at the origin. A repeated endpoint
of excessive charge is killed by the wall at its actual location.
These facts require only the sample along the main tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Pole (ends tip remote remote_ne_tip remote_ne_zero tip_ne_zero)
open Critical.Interaction (radius)
open Return (Tail)
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {d : ℕ}

theorem high_two_at (U : Tail) (ν : State) (z : UnitFn) (Γ : Ring.Gauge)
    (k : ℕ) (a : Point 2 × ℝ) :
    Top.D (highAt U ν z Γ a) (false :: replicate (k+1) true) true false (k+1) 2 =
      farAt U ν z Γ k a.1 a.2 := by
  rw [Top.D, highAt, ranked_local_at U _ _ _ _ _ _ _ _ _ _ Bool.false_ne_true,
    Complex.ofReal_re, show k+1+1-2 = k by omega, List.map_append, List.map_replicate,
    List.map_replicate]
  change (Γ.kernel 0 a.1)⁻¹ *
    joint U ν z ([0, 0] ++ replicate k tip) ([a.1] ++ replicate (k+1) (remote a.2)) /
      Γ.radial a.2 ^ (k+1) = _
  rw [farAt, inv_mul_eq_div]
  ring

variable (q : Cycle)

theorem high_zero_at (h : SampleAt ν S z μ Γ q.main)
    (hd : Terminal.Degree (unitReading μ) d) (i : Bool) :
    ∀ᶠ a in cone q,
      highAt q.main ν z Γ a (replicate (d+1) i) (false :: replicate d true) = 0 := by
  filter_upwards [cone_coord q] with a ha
  obtain ⟨w, hw, hv, hr⟩ := Pole.ends_wall ha a.2 i
  have hy : ∀ u ∈ [] ++ (a.1 :: replicate d (remote a.2)), 0 < w.gap u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv
    · rwa [List.eq_of_mem_replicate hu]
  have hz := joint_cap_on h.toSnapshot (hd.zero (d+1) (Nat.lt_succ_self _)) hw hy (by simp)
  rw [List.append_nil] at hz
  rw [highAt, ranked_local_at q.main _ _ _ _ _ _ _ _ _ _ Bool.false_ne_true, List.map_replicate, hz,
    mul_zero, zero_div, Complex.ofReal_zero]

private theorem cone_ends : ∀ᶠ a in cone q, ∀ i, ends i ≠ a.1 :=
  Pole.cone_ends.filter_mono (cone_le_full q)

theorem high_result_at (h : SeparatedBound ν z) (Γ : Ring.Gauge) :
    ∀ᶠ a in cone q, Stable.Result (highAt q.main ν z Γ a) := by
  filter_upwards [cone_ends q, (cone_snd_atTop q).eventually (eventually_gt_atTop 0)] with a ha hr
  refine ranked_result_at q.main h Γ ends true
    (inv_pos.mpr (Ring.Control.kernel_pos Γ (ha true))).le hr ?_ ha
  rintro (_ | _)
  · exact (remote_ne_tip _).symm
  · exact (remote_ne_zero _).symm

private theorem high_local_at (h : SampleAt ν S z μ Γ q.main) (i : Bool) :
    (fun a => highAt q.main ν z Γ a [i] [false]) =ᶠ[cone q]
      fun a => (((Γ.kernel 0 a.1)⁻¹ * Γ.kernel (ends i) a.1 : ℝ) : ℂ) := by
  filter_upwards [cone_ends q] with a ha
  simpa only [highAt, List.map_cons, List.map_nil, List.replicate_zero, pow_zero, div_one,
    h.joint_pair (ha i)] using
    ranked_local_at q.main ν z Γ a.2 (Γ.kernel 0 a.1)⁻¹ ends true a.1 [i] 0
      (show false ≠ true by decide)

theorem high_near_at (h : SampleAt ν S z μ Γ q.main) :
    Tendsto (fun a => highAt q.main ν z Γ a [true] [false]) (cone q) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [high_local_at q h true, cone_ends q] with a ha he
  rw [ha, show ends true = 0 by rfl,
    inv_mul_cancel₀ (Ring.Control.kernel_pos Γ (show 0 ≠ a.1 from he true)).ne', Complex.ofReal_one]

theorem high_other_at (h : SampleAt ν S z μ Γ q.main) :
    Tendsto (fun a => highAt q.main ν z Γ a [false] [false]) (cone q) (𝓝 0) := by
  have hv : Tendsto Prod.fst (cone q) (𝓝 0) := (cone_fst q).mono_right nhdsWithin_le_nhds
  have hr : Tendsto (fun a => radius (0 - a.1)) (cone q) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, sub_zero, show radius 0 = 0 by simp [radius]] using
        (radius_continuous.tendsto _).comp (hv.const_sub 0)
    filter_upwards [cone_ends q] with a ha
    exact radius_pos (sub_ne_zero.mpr (ha true))
  have hp : Tendsto (fun a => (Γ.kernel 0 a.1)⁻¹) (cone q) (𝓝 0) :=
    (h.control.singular.comp hr).inv_tendsto_atTop
  have ht : Tendsto (fun a => Γ.kernel tip a.1) (cone q) (𝓝 (Γ.kernel tip 0)) :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr tip_ne_zero))).tendsto.comp
      ((radius_continuous.tendsto _).comp (hv.const_sub tip))
  have hc := (hp.mul ht).ofReal
  rw [zero_mul, Complex.ofReal_zero] at hc
  exact hc.congr' (high_local_at q h false).symm

theorem high_eq (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) :
    high U ν z Δ = highAt U ν z (Ring.homogeneous Δ) := rfl

theorem high_two (U : Tail) (ν : State) (z : UnitFn) (Δ : ℝ) (k : ℕ) (a : Point 2 × ℝ) :
    Top.D (high U ν z Δ a) (false :: replicate (k+1) true) true false (k+1) 2 =
      far U ν z Δ k a.1 a.2 :=
  high_two_at U ν z (Ring.homogeneous Δ) k a

theorem high_zero (h : Sample ν S z μ Δ q.main)
    (hd : Terminal.Degree (unitReading μ) d) (i : Bool) :
    ∀ᶠ a in cone q,
      high q.main ν z Δ a (replicate (d+1) i) (false :: replicate d true) = 0 :=
  high_zero_at q h.general hd i

theorem high_result (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    ∀ᶠ a in cone q, Stable.Result (high q.main ν z Δ a) := by
  have _ := hg
  exact high_result_at q h.separated (Ring.homogeneous Δ)

theorem high_near (h : Sample ν S z μ Δ q.main) :
    Tendsto (fun a => high q.main ν z Δ a [true] [false]) (cone q) (𝓝 1) := by
  rw [high_eq]
  exact high_near_at q h.general

theorem high_other (h : Sample ν S z μ Δ q.main) :
    Tendsto (fun a => high q.main ν z Δ a [false] [false]) (cone q) (𝓝 0) := by
  rw [high_eq]
  exact high_other_at q h.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
