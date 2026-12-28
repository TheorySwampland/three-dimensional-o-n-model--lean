module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Secant
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! Sampling a continuum sector at the apertures of the fixed-angle
and moving-angle inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B z : ℝ} {b : ℕ → ℝ}
  {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- A sequence of positive apertures for the real-angle sector. -/
structure Aperture (b : ℕ → ℝ) (B : ℝ) : Prop where
  valid : ∀ k, b k ∈ Ioc 0 B
  order : Antitone b
  small : Tendsto b atTop (𝓝[>] 0)

/-- The geometric apertures actually used in the local transport table. -/
def opening (z : ℝ) (k : ℕ) := Real.exp (Window.aperture z k)

theorem opening_valid (hz : Real.exp z ≤ B) : Aperture (opening z) B := by
  refine ⟨fun k => ⟨Real.exp_pos _, ?_⟩, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (sub_le_self _
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Nat.cast_nonneg k)))).trans hz
  · intro i j hij
    exact Real.exp_le_exp.mpr (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num)))
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun _ => Real.exp_pos _⟩
    have h := ((Window.arm_tendsto.mono_right nhdsWithin_le_nhds).pow 16).const_mul (Real.exp z)
    change Tendsto (fun k => Real.exp (Window.aperture z k)) atTop (𝓝 0)
    simpa only [Window.aperture_exp, zero_pow (by decide : (16 : ℕ) ≠ 0), mul_zero]
      using h

theorem Sector.samples (h : Sector M U B) (hb : Aperture b B)
    (i j : ℕ) (hij : i ≤ j) (x y : ℝ) :
    (M ∘ b) j x y ≤ (M ∘ b) i x y :=
  h.order x y (hb.valid j) (hb.valid i) (hb.order hij)

omit [IsProbabilityMeasure ρ] in
theorem Sector.inner_samples (h : Sector M U B) (hi : Inner M ρ B) (hb : Aperture b B)
    (i j : ℕ) (hij : i ≤ j) (x y : ℝ) :
    (mixture M ρ ∘ b) j x y ≤ (mixture M ρ ∘ b) i x y := by
  apply integral_mono_ae (hi.integrable _ (hb.valid j) x y) (hi.integrable _ (hb.valid i) x y)
  filter_upwards [hi.support] with r hr
  have hm (k : ℕ) : b k * r ∈ Ioc 0 B :=
    ⟨mul_pos (hb.valid k).1 hr.1,
      (mul_le_of_le_one_right (hb.valid k).1.le hr.2).trans (hb.valid k).2⟩
  exact h.order x y (hm j) (hm i) (mul_le_mul_of_nonneg_right (hb.order hij) hr.1.le)

/-- Joint measurability of M suffices for all the power mixtures.
No joint measurability of the underlying field orbit is needed. -/
theorem measurable_mixture
    (hm : Measurable (fun w : (ℝ × ℝ) × ℝ => M w.2 w.1.1 w.1.2)) (u : ℝ) :
    Measurable (Function.uncurry (mixture M ρ u)) := by
  have hs : Measurable (fun w : (ℝ × ℝ) × ℝ => M (u * w.2) w.1.1 w.1.2) :=
    hm.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd))
  exact hs.stronglyMeasurable.integral_prod_right'.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
