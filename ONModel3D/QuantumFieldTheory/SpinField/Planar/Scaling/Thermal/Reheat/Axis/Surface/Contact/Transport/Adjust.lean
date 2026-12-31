module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Grids
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Transport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The lower estimate on the smoothed secant holds uniformly on
compact translates of the chosen thermal clocks. It suffices to fix
the aperture before passing to the mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Real Set MeasureTheory
open UniqueCFT.Entropy.Sweep (pairLog)
open Equator.Loop.Time (driver angleRate)
open Equator.Loop.Time.Drift (span span_mem exponent exponent_pos cut_small
  cuts reading)
open Equator.Loop.Time.Solo (signal q mask smooth_mono smooth_diff weighted_diff)
open Equator.Loop.Probe.Straight (arm)
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

variable {b : ℕ → Length.Band} {t : ℕ → ℝ} {α v p z : ℝ}

theorem gap_weighted (h : Drift.Input) (β : Length.Band) (ha : 0 < α)
    (hv : 0 < v) (u : ℝ) : Weighted α (gap β v) u :=
  weighted_diff (Drift.Prefix.secant h β ha hv u) (Drift.Solo.strip_weighted h β ha u)

theorem Prices.shortfall (h : Prices b t) (a : Drift.Input) (ha : 0 < α) :
    ∃ D ≥ (0:ℝ), ∀ v ∈ Ioc (0:ℝ) 1, ∀ y z : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Icc y z,
      smooth α (pairLog (entropy (b i))) (t i+x) -
        smooth α (arm (entropy (b i)) v) (t i+x) ≤ D * v^(1/8:ℝ) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨_,_,hq⟩ := a.panels
  have hs := hq.strips b
  obtain ⟨L,hL,hl⟩ := hs.bound
  refine ⟨K+1,by positivity,fun v hv y z => eventually_all fun U hU => ?_⟩
  filter_upwards [(h U hU).compact hs ha hK hv y z] with i hi x hx
  have hx₁ := Drift.Solo.strip_weighted a (b i) ha (t i+x)
  have hx₂ := Drift.Prefix.secant a (b i) ha hv.1 (t i+x)
  rw [← smooth_diff hx₁ hx₂]
  refine (smooth_mono ha (weighted_diff hx₁ hx₂)
    (negative_integrable ha hv.1 hL hl i (t i+x)) ?_).trans (hi x hx)
  intro u
  rw [← neg_sub]
  exact le_max_right _ _

def Adjusted (b : ℕ → Length.Band) (t : ℕ → ℝ) (α p z : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ l r : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc l r,
    ∀ x ≤ Equator.Window.aperture z k,
      reading (entropy (b i)) α p k x (t i+s) - e k ≤
        smooth α (driver (entropy (b i)) p x) (t i+s) -
          1/128 * smooth α (fun u => angleRate (entropy (b i)) p (u,x)) (t i+s)

theorem Prices.adjust (h : Prices b t) (a : Drift.Input) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ ∈ Ioc (0:ℝ) (1/384), ∀ p ∈ Ioc (0:ℝ) p₀, ∀ z ≤ (0:ℝ),
      ∃ e : ℕ → ℝ, Summable e ∧ Adjusted b t α p z e := by
  obtain ⟨δ,C,A,hδ,hδ',hC,hA,hflow⟩ := Drift.Solo.bound a ha.1 ha.2
  obtain ⟨B,hB,hcut⟩ := Drift.Retained.bound a ha.1 ha.2
  obtain ⟨K,hK,hx⟩ := Drift.Solo.strip_bound a ha.1
  obtain ⟨D,hD,hl⟩ := h.shortfall a ha.1
  refine ⟨min (1/384) (1/(4*C)),⟨by positivity,min_le_left ..⟩,?_⟩
  rintro p ⟨hp,hp'⟩ z hz
  have hcuts := cuts hC hδ hp (hp'.trans (min_le_right ..)) z
  have hp₁ := hp'.trans (min_le_left ..)
  have hp₂ : p ≤ 1/12 := hp₁.trans (by norm_num)
  have hγ : (0:ℝ) < 1/8 := by norm_num
  refine ⟨Equator.Window.lossRate (Equator.Loop.Time.Drift.cost A B K D) (exponent (1/8)),
    Equator.Window.summable_lossRate _ (exponent_pos hγ),?_⟩
  filter_upwards [hcuts,cut_small hz B hB hγ] with k hk hu l r
  filter_upwards [hl _ (span_mem k) l r] with i hi s hs x hx'
  obtain ⟨he,hsmall⟩ := hk x hx'
  have he' : exp x ∈ Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,he.trans (hδ'.le.trans (by norm_num))⟩
  let u := t i+s
  have hmask := Drift.Solo.mask_lower a (b i) ha.1 hC.le hp he' hsmall u
  have hhalf : smooth α (signal (entropy (b i)) (q p 1)) u ≤
      2 * smooth α (signal (entropy (b i)) (mask C p (exp x))) u := by linarith only [hmask]
  exact Equator.Loop.Time.Drift.budget hA.le hB hK hD hz hx' (hu x hx')
    (hx (b i) u) (Drift.arm_positive a (b i) ha.1 k u)
    hhalf (hcut (b i) p ⟨hp,hp₁⟩ _ he' C hC.le hsmall _ (span_mem k) u)
    (fun _ => hi s hs) (hflow (b i) p ⟨hp,hp₂⟩ x u he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
