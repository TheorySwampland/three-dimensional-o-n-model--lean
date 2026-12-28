module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Sector
import Mathlib.Tactic.Linarith

/-! Interpolate the mean before changing to a single angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ} {t b d : ℕ → ℝ} {f : ℝ → ℝ}

namespace Sector

variable (h : Sector M U B)

include h

/-- Interpolate between arbitrary fixed positive angles. No rate or
ratio restriction is imposed on either sequence of angles. -/
theorem change_aperture (hb : Tendsto b atTop (𝓝[>] 0)) (hd : Tendsto d atTop (𝓝[>] 0))
    (hr : Reads (M ∘ b) t f) : Reads (M ∘ d) t f := by
  intro R ε he
  have hv := hr R ε he
  obtain ⟨k, hk, hk₀, hkB⟩ := (hv.and ((hb.eventually self_mem_nhdsWithin).and
    ((hb.mono_right nhdsWithin_le_nhds).eventually_le_const h.positive))).exists
  have hkp : 0 < b k := hk₀
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually_le_const hkp] with j hj₀ hj
  have hjp : 0 < d j := hj₀
  obtain ⟨l, hl, hl₀, hlj⟩ := (hv.and ((hb.eventually self_mem_nhdsWithin).and
    ((hb.mono_right nhdsWithin_le_nhds).eventually_le_const hjp))).exists
  have hjB : d j ∈ Ioc 0 B := ⟨hjp, hj.trans hkB⟩
  filter_upwards [hk, hl] with i hi hi' x y hx hy
  exact abs_lt.mpr
    ⟨(abs_lt.mp (hi' x y hx hy)).1.trans_le (sub_le_sub
      (h.order _ _ ⟨hl₀, hlj.trans hjB.2⟩ hjB hlj) le_rfl),
      (sub_le_sub (h.order _ _ hjB ⟨hkp, hkB⟩ hj) le_rfl).trans_lt
        (abs_lt.mp (hi x y hx hy)).2⟩

/-- The endpoint reading has the same two-label limit as its sector
mean, by comparing the angle with its double before shrinking it. -/
theorem endpoint (hb : Tendsto b atTop (𝓝[>] 0)) (hd : Tendsto d atTop (𝓝[>] 0))
    (hr : Reads (M ∘ b) t f) : Reads (U ∘ d) t f := by
  have hd' : Tendsto (fun j => 2 * d j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using ((hd.mono_right nhdsWithin_le_nhds).const_mul 2)
    · exact (hd.eventually self_mem_nhdsWithin).mono fun _ hj =>
        mul_pos zero_lt_two (show 0 < _ from hj)
  intro R ε he
  have he' : 0 < ε / 4 := by linarith only [he]
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd'.mono_right nhdsWithin_le_nhds).eventually_le_const h.positive,
    h.change_aperture hb hd hr R _ he', h.change_aperture hb hd' hr R _ he'] with k hk hkB hl hu
  filter_upwards [hl, hu] with i hi hi' x y hx hy
  have hk₀ : 0 < d k := hk
  have ha := (abs_lt.mp (hi x y hx hy)).1
  have hb' := (abs_lt.mp (hi' x y hx hy)).2
  have hu' := h.upper hk₀ hkB (t i + x) (t i + y)
  have hl' := h.lower (b := d k) ⟨hk₀, by linarith only [hk₀, hkB]⟩ (t i + x) (t i + y)
  simp only [Function.comp_apply] at ha hb' ⊢
  exact abs_lt.mpr ⟨by linarith only [ha, hl', he], by linarith only [ha, hb', hu', he]⟩

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
