module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Nearby
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a compact time window the angular derivative only needs to
control one smoothed gap. Any missed radius forces an increase at
every point of the next unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Set MeasureTheory Real
open Equator.Loop.Time.Drift (span span_mem span_tendsto)
open Equator.Window (slope_of_deriv)
open UniqueCFT.Selection.Loop
open scoped Topology

variable {b : ℕ → Length.Band} {t e : ℕ → ℝ} {α w C d K : ℝ} {U : Ultrafilter ℕ}
    {M : ℕ → ℕ → ℝ → ℝ}

structure Budget (b : ℕ → Length.Band) (t : ℕ → ℝ) (α w : ℝ)
    (M : ℕ → ℕ → ℝ → ℝ) (e : ℕ → ℝ) : Prop where
  kernel : 0 < α
  weight : 0 < w
  loss : Tendsto e atTop (𝓝 0)
  bounded : ∃ B : ℝ, ∀ᶠ k in atTop, ∀ r : ℝ, ∀ᶠ i in atTop, |M i k r| ≤ B
  rate : ∀ᶠ k in atTop, ∀ a z : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Icc a z,
    Weighted α (gap (b i) (span k)) (t i + x) ∧ ∃ y : ℝ,
      HasDerivAt (M i k) y x ∧ -e k ≤ y ∧
      w * smooth α (gap (b i) (span k)) (t i + x) ≤ y + e k

variable (f : Budget b t α w M e) (hU : (U : Filter ℕ) ≤ atTop)

include f hU

theorem Budget.rise (a z : ℝ) (ha : a ≤ z) : Rise M U a z 0 := by
  refine ⟨fun k => e k * (z-a),by simpa only [zero_mul] using f.loss.mul_const (z-a),?_⟩
  filter_upwards [f.rate] with k hk
  filter_upwards [(hk a z).filter_mono hU] with i hi
  have h := slope_of_deriv (f := M i k) (a := a) (b := z) (d := e k) fun x hx => by
    obtain ⟨y,hy,hl,_⟩ := (hi x hx).2
    exact ⟨y,hy,hl⟩
  linarith only [h.loss (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha]

theorem Budget.miss (a : Rectangle.Strips b C d) (hm : Moving b t U K) (hK : 0 ≤ K)
    {R δ s : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1)
    (h : ∀ᶠ i in U, ¬Nearby (b i) (t i+s) R δ) :
    Rise M U s (s+1) (w*(toll α R δ/2)) := by
  obtain ⟨L,hL,hl⟩ := a.bound
  have hn := span_tendsto.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun k => (K+1)*span k^(1/8:ℝ)) atTop (𝓝 0) := by
    have hp := ((continuousAt_id (x := (0:ℝ))).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/8))).tendsto
    have h' := (hp.comp hn).const_mul (K+1)
    simpa only [Function.comp_def,id_eq,zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),mul_zero] using h'
  have ht := toll_pos f.kernel hδ.1 R
  refine ⟨e,f.loss,?_⟩
  filter_upwards [f.rate,hn.eventually_le_const hδ.1,hs.eventually_lt_const (half_pos ht)]
    with k hk hk' hs'
  filter_upwards [(hk s (s+1)).filter_mono hU,hm.compact a f.kernel hK (span_mem k) s (s+1),h]
    with i hi hi' hne
  let D := w*(toll α R δ/2)
  have hc := slope_of_deriv (f := M i k) (a := s) (b := s+1) (d := e k-D) fun x hx => by
    obtain ⟨hg,y,hy,_,hle⟩ := hi x hx
    refine ⟨y,hy,?_⟩
    have hq : toll α R δ/2 ≤ smooth α (gap (b i) (span k)) (t i+x) := by
      by_contra! hh
      have hneg := (hi' x hx).trans_lt hs'
      have hn' := negative_integrable f.kernel (span_mem k).1 hL hl i (t i+x)
      have hsmall := add_lt_add hh hneg
      rw [add_halves] at hsmall
      have he : t i+x = t i+s+(x-s) := by ring
      rw [he] at hg hn' hsmall
      exact hne (nearby f.kernel hδ ⟨(span_mem k).1,hk'⟩
        ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩ hg hn' hsmall)
    unfold D
    linarith only [hle,mul_le_mul_of_nonneg_left hq f.weight.le]
  have hh := le_add_of_nonneg_right (a := s) zero_le_one
  have h' := hc.loss (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  rw [add_sub_cancel_left,mul_one] at h'
  unfold D at h'
  linarith only [h']

theorem Budget.nearby (a : Rectangle.Strips b C d) (hm : Moving b t U K) (hK : 0 ≤ K)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (R : ℝ) {δ : ℝ} (hδ : δ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ j in atTop, ∀ᶠ i in U, Nearby (b i) (t i+s j) R δ := by
  obtain ⟨B,hB⟩ := f.bounded
  have hb : ∀ᶠ k in atTop, ∀ r : ℝ, ∀ᶠ i in U, |M i k r| ≤ B :=
    hB.mono fun _ hk r => (hk r).filter_mono hU
  exact quiet_orbit (Q := fun r i => Nearby (b i) (t i+r) R δ) hs hb
    (f.rise hU) (mul_pos f.weight (half_pos (toll_pos f.kernel hδ.1 R)))
    fun _ h => f.miss hU a hm hK hδ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
