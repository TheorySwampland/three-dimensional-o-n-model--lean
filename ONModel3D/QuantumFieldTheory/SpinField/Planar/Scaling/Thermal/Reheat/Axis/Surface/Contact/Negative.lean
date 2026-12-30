module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Charge
public import UniqueCFT.Selection.Loop.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Smoothing the negative part of the measured gap gives a uniform
bound on compact time intervals. At a shifted center the exceptional
set of radii translates by a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter Real Set MeasureTheory
open Equator.Window.Pulse
open Equator.Loop.Time
open Equator.Loop.Probe.Straight (arm reading_continuous)
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

variable {b : ℕ → Length.Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ}
    {α v K C d L : ℝ}

def negative (β : Length.Band) (v s : ℝ) := max 0 (-gap β v s)

theorem negative_nonneg (β : Length.Band) (v s : ℝ) : 0 ≤ negative β v s := le_max_left ..

theorem negative_bound (β : Length.Band) (hv : 0 < v) (hL : 0 ≤ L) {s : ℝ}
    (hu : pairLog (entropy β) s ≤ L) : negative β v s ≤ L := by
  refine max_le hL ?_
  unfold gap
  rw [neg_sub]
  exact (sub_le_self _ ((ordered β s).nonneg v hv)).trans hu

theorem gap_measurable (β : Length.Band) (hv : 0 < v) : Measurable (gap β v) :=
  (Equator.Loop.Probe.Straight.Edge.measurable_arm (strip β) hv).sub
    (reading_continuous (strip β)).measurable

theorem negative_integrable (ha : 0 < α) (hv : 0 < v)
    (hL : 0 ≤ L) (h : ∀ i s, pairLog (entropy (b i)) s ∈ Icc 0 L) (i : ℕ) (u : ℝ) :
    Integrable (fun y => timeKernel α y * negative (b i) v (u + y)) := by
  have hm : Measurable (negative (b i) v) :=
    measurable_const.max (gap_measurable (b i) hv).neg
  have hk : Measurable (timeKernel α) := by unfold timeKernel; fun_prop
  apply ((kernel_integrable ha).mul_const L).mono'
    (hk.mul (hm.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  filter_upwards with y
  change ‖timeKernel α y * negative (b i) v (u+y)‖ ≤ timeKernel α y * L
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (timeKernel_nonneg ha _) (negative_nonneg ..))]
  exact mul_le_mul_of_nonneg_left (negative_bound _ hv hL (h i _).2) (timeKernel_nonneg ha _)

theorem Moving.compact (h : Moving b t U K) (a : Rectangle.Strips b C d)
    (ha : 0 < α) (hK : 0 ≤ K) (hv : v ∈ Ioc (0:ℝ) 1) (p q : ℝ) :
    ∀ᶠ i in U, ∀ s ∈ Icc p q, smooth α (negative (b i) v) (t i+s) ≤ (K+1)*v^(1/8:ℝ) := by
  obtain ⟨L,hL,hl⟩ := a.bound
  apply Lower.compact_test isCompact_Icc
  intro s _ x hx
  let B := K*v^(1/8:ℝ)
  have hB : 0 ≤ B := mul_nonneg hK (rpow_nonneg hv.1.le _)
  let f (i : ℕ) (y : ℝ) := timeKernel α y * negative (b i) v (t i+x i+y)
  have hi (i : ℕ) : Integrable (f i) := negative_integrable ha hv.1 hL hl i _
  have hm : ∀ᵐ r : ℝ, ∀ y : ℕ → ℝ, Tendsto y U (𝓝 r) →
      ∀ᶠ i in U, f i (y i) ≤ timeKernel α (y i) * B := by
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae h]
      with r hr y hy
    filter_upwards [hr (fun i => x i + y i) (hx.add hy) v hv] with i hi
    apply mul_le_mul_of_nonneg_left _ (timeKernel_nonneg ha _)
    rw [add_assoc]
    exact max_le hB hi
  have hlim := Lower.average hi ((kernel_integrable ha).mul_const B)
    ((kernel_integrable ha).mul_const L) (fun y => mul_nonneg (timeKernel_nonneg ha y) hB)
    (fun y => mul_nonneg (timeKernel_nonneg ha y) hL)
    (fun i y => mul_le_mul_of_nonneg_left (negative_bound _ hv.1 hL (hl i _).2)
      (timeKernel_nonneg ha _)) hm (rpow_pos_of_pos hv.1 (1/8:ℝ))
  rw [integral_mul_const,kernel_mass ha,one_mul] at hlim
  rw [add_mul K,one_mul]
  exact hlim

theorem eventually_all {P : ℕ → Prop}
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop → ∀ᶠ i in U, P i) :
    ∀ᶠ i in atTop, P i := by
  by_contra hn
  have hb := frequently_iff_neBot.mp (not_eventually.mp hn)
  obtain ⟨U,hU⟩ := exists_ultrafilter_le (atTop ⊓ 𝓟 {i | ¬P i})
  have hu := le_inf_iff.mp hU
  have hn' : ∀ᶠ i in U, ¬P i := le_principal_iff.mp hu.2
  obtain ⟨i,hi,hi'⟩ := ((h U hu.1).and hn').exists
  exact hi' hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
