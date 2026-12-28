module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link
import Mathlib.Tactic.FieldSimp

/-! Uniform control of the varying links on separated shells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Collision.Ring (link spinUnit)
open Collision.Odd (Between Inside)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {u : ℝ}

theorem link_close_at {Γ : Ring.Gauge} (h : Control ν z Γ)
    {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Γ.net, ∀ p w : Site,
      ‖point n p‖ ≤ δ → Between n r w →
      |Ring.link (ν n) z n p w / Γ.kernel 0 (point n w) - 1| ≤ γ := by
  let K := Metric.closedBall (0 : Point 2) (2*r) ∩ {y | r/2 ≤ ‖y‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  let P (d : ℝ) (n : ℕ) (y : Point 2) :=
    ∀ p w : Site, ‖point n p‖ ≤ d → point n w = y →
      |Ring.link (ν n) z n p w / Γ.kernel 0 y - 1| ≤ γ
  have hu : ∀ᶠ a in (𝓝[>] (0 : ℝ) ×ˢ Γ.net) ×ˢ 𝓝ˢ K, P a.1.1 a.1.2 a.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro y hy
    have hxy : 0 ≠ y := (norm_pos_iff.mp ((half_pos hr).trans_le hy.2)).symm
    have hd := radius_pos (sub_ne_zero.mpr hxy)
    have hradius : Continuous (fun x : Point 2 => Critical.Interaction.radius (0 - x)) :=
      radius_continuous.comp (continuous_const.sub continuous_id)
    have hc : ContinuousAt (Γ.kernel 0) y :=
      (h.continuous hd).comp (f := fun x : Point 2 => Critical.Interaction.radius (0 - x))
        (x := y) hradius.continuousAt
    have hk : Γ.kernel 0 y ≠ 0 := (Γ.positive hd).ne'
    have hq : ContinuousAt (fun a : ℝ × Point 2 => a.1 / Γ.kernel 0 a.2) (Γ.kernel 0 y, y) :=
      continuousAt_fst.div (hc.comp (f := Prod.snd) (x := (Γ.kernel 0 y, y)) continuousAt_snd) hk
    obtain ⟨ε,hε,hclose⟩ := Metric.continuousAt_iff.mp hq γ hγ
    obtain ⟨δ,hδ,hn⟩ := h.near hxy hε
    have hs : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ δ :=
      (eventually_le_nhds hδ).filter_mono nhdsWithin_le_nhds
    have hw : ∀ᶠ x in 𝓝 y, dist x y < min δ ε := Metric.ball_mem_nhds y (lt_min hδ hε)
    refine ((hs.prod_mk hn).prod_mk hw).mono ?_
    rintro ⟨⟨d,n⟩,x⟩ ⟨⟨hd',hn'⟩,hx⟩ p w hp hw'
    change point n w = x at hw'
    subst x
    have hl := hn' p w (by rw [dist_zero_right]; exact hp.trans hd')
      (lt_min_iff.mp hx).1.le
    have he := hclose (x := (Ring.link (ν n) z n p w, point n w)) (by
      rw [Prod.dist_eq]
      exact max_lt (by rw [Real.dist_eq]; exact hl) (lt_min_iff.mp hx).2)
    simpa only [Real.dist_eq, div_self hk] using he.le
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and hu.curry.curry).exists
  refine ⟨δ,hδ,hb.mono fun n hn p w hp hw => ?_⟩
  have hw' : point n w ∈ K := ⟨Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact hw.upper),hw.lower⟩
  exact hn.self_of_nhdsSet _ hw' p w hp rfl

theorem link_bound_at (h : Control ν z Γ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ p v : Site, Inside n u p → Between n u v →
      |link (ν n) z n p v| ≤ 256 * Γ.rate u := by
  filter_upwards [edge_quarter h hu] with n hn p v hp hv
  have h₀ : 0 ≤ link (ν n) z n p v :=
    mul_nonneg (sq_nonneg _) ((h.free n).twoPoint_nonneg _)
  rw [abs_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left (hn p v (hv.dist_inner hp)) (sq_nonneg (spinUnit z n))).trans_eq ?_
  have hs := Ring.spinUnit_pos z n
  rw [Ring.rightUnitAt, Ring.leftUnit]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
