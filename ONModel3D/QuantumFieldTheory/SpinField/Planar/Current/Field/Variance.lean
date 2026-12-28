module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Result

/-! A box-scale test for magnetization in the positive field.
The near-pair bound and the common-end variance estimate control
the second-harmonic response on every sufficiently large torus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Threshold (Side)
open scoped Topology

variable {ν : State} {δ A : ℝ}

theorem meeting_response (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : Side in atTop,
      (h * ∑ z, periodicResponse L h z) ^ 4 ≤ K * (h * magnet h * meeting ν (2^j) h) + ε := by
  obtain ⟨a,C,ha,hC,hclose⟩ := Pair.local_cost hν hδ hA hy
  refine ⟨a,64*(2*C+6),ha,by positivity,fun j h hh hm ε he => ?_⟩
  filter_upwards [hclose j h hh hm,Susceptibility.Kernel.eventually_injOn (box (2^j)),
    (Variance.tendsto_m hh).eventually (Ioi_mem_nhds (magnet_pos hh)),
    Variance.eventual_bound ν (2^j) hC.le hh he] with L hL hi hp hu
  exact (Variance.finite hh (le_of_lt hp) hi hL).trans hu

theorem dose_upper (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (hs : Twist.Row.SingleRoot ν) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  obtain ⟨a,ha,hr⟩ := Twist.Sine.row hν hδ hA hy hs
  obtain ⟨c,K,hc,hK,hj⟩ := meeting_response hν hδ hA hy
  refine test_of_overlap hν hδ hA hy (lt_min ha hc) ?_ ?_
  · intro b hb
    obtain ⟨R,hR⟩ := hr b hb
    exact ⟨R,fun j h hh hm hn => hR j h hh hm
      (hn.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.sqrt_nonneg _)))⟩
  intro b hb
  exact ⟨K,hK,fun j h hh _ hn _ => hj j h hh
    (hn.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.sqrt_nonneg _)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
