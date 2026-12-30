module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Negative
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One inexpensive smoothed observation supplies a nearby measured
radius for every interval of a compact time window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Real Set MeasureTheory
open Equator.Window.Pulse Equator.Loop.Time
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy.Sweep
open scoped Topology

def Nearby (β : Length.Band) (t R δ : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ R → ∃ y ∈ Icc s (s+δ), gap β δ (t+y) ≤ δ

def toll (α R δ : ℝ) := δ * (timeKernel α (R+2) * δ)

variable {β : Length.Band} {α R δ t v w : ℝ}

theorem toll_pos (ha : 0 < α) (hδ : 0 < δ) (R : ℝ) : 0 < toll α R δ := by
  unfold toll timeKernel
  positivity

theorem nearby (ha : 0 < α) (hδ : δ ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) δ)
    (hw : w ∈ Icc (0:ℝ) 1)
    (hg : Weighted α (gap β v) (t+w)) (hn : Weighted α (negative β v) (t+w))
    (h : smooth α (gap β v) (t+w) + smooth α (negative β v) (t+w) < toll α R δ) :
    Nearby β t R δ := by
  intro s hs
  by_contra! hh
  let I := Icc (s-w) (s+δ-w)
  let f (x : ℝ) := timeKernel α x * gap β v (t+w+x) + timeKernel α x * negative β v (t+w+x)
  have hi : Integrable f := Integrable.add hg hn
  have hp (x : ℝ) : 0 ≤ f x := by
    unfold f
    rw [← mul_add]
    exact mul_nonneg (timeKernel_nonneg ha _) (by
      have h : -gap β v (t+w+x) ≤ negative β v (t+w+x) := le_max_right _ _
      linarith only [h])
  have hu (x : ℝ) (hx : x ∈ I) : timeKernel α (R+2)*δ ≤ f x := by
    have hx' : w+x ∈ Icc s (s+δ) := by
      constructor <;> linarith only [hx.1,hx.2]
    have hd : δ ≤ gap β v (t+w+x) := by
      rw [add_assoc]
      exact (hh _ hx').le.trans (sub_le_sub
        ((ordered β _).secant hv.1 hδ.1 hv.2) le_rfl)
    have hx'' : |x| ≤ |R+2| :=
      (abs_le.mpr ⟨by linarith only [hx.1,(abs_le.mp hs).1,hw.2],
        by linarith only [hx.2,(abs_le.mp hs).2,hw.1,hδ.2]⟩).trans (le_abs_self _)
    have hk : timeKernel α (R+2) ≤ timeKernel α x :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hx'' (neg_nonpos.mpr ha.le))) (half_pos ha).le
    exact (mul_le_mul hk hd hδ.1.le (timeKernel_nonneg ha _)).trans
      (le_add_of_nonneg_right (mul_nonneg (timeKernel_nonneg ha _) (negative_nonneg ..)))
  have hs' : (∫ _ in I, timeKernel α (R+2) * δ) ≤ ∫ x, f x :=
    (setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc hu).trans
      (setIntegral_le_integral hi (.of_forall hp))
  have hd : s-w ≤ s+δ-w := by linarith only [hδ.1]
  rw [show I = Icc (s-w) (s+δ-w) from rfl,setIntegral_const,
    Real.volume_real_Icc_of_le hd,smul_eq_mul,show s+δ-w-(s-w) = δ by ring] at hs'
  apply h.not_ge
  unfold smooth
  rw [← integral_add hg hn]
  exact hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
