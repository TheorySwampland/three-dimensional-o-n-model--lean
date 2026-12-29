module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Prefix.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower.Secant
import Mathlib.Tactic.Positivity

/-! Conditional late-time estimates on the measured plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p M C : ℝ}

/-- The physical comparison uses one subsequence and one ultrafilter
for all good radii, including perturbations of the sampling radius. -/
def Moving (S : Finset Sweep.Site → ℝ) (α p M C : ℝ) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    (∀ i, smooth α (Solo.signal S (Solo.q p 1)) (t i) ≤ M) →
    ∃ (τ : ℕ → ℕ) (U : Ultrafilter ℕ), ∀ᵐ s,
      ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ v ∈ Ioc (0:ℝ) 1, ∀ᶠ i in U,
        pairLog S (t (τ i) + x i) - Probe.Straight.arm S v (t (τ i) + x i) ≤
          C * exp (α*|x i|) * v ^ (1/8:ℝ)

/-- A threshold is chosen separately at each length. No existence of
arbitrarily late times satisfying the height constraint is needed. -/
def Late (S : Finset Sweep.Site → ℝ) (α p M : ℝ) : Prop :=
  ∃ γ D v₀ : ℝ, 0 < γ ∧ 0 ≤ D ∧ 0 < v₀ ∧ ∀ v ∈ Ioc 0 v₀, ∀ᶠ t in atTop,
    smooth α (Solo.signal S (Solo.q p 1)) t ≤ M →
    smooth α (pairLog S) t - smooth α (Probe.Straight.arm S v) t ≤ D * v ^ γ

private theorem sequence_test {P Q : ℝ → Prop}
    (h : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → (∀ i, P (t i)) → ∃ i, Q (t i)) :
    ∀ᶠ t in atTop, P t → Q t := by
  by_contra h₀
  have he (n : ℕ) : ∃ t : ℝ, n ≤ t ∧ P t ∧ ¬ Q t := by
    obtain ⟨t,ht,hp⟩ := ((not_eventually.mp h₀).and_eventually
      (eventually_ge_atTop (n:ℝ))).exists
    exact ⟨t,hp,not_imp.mp ht⟩
  choose t ht hp hq using he
  obtain ⟨i,hi⟩ := h t (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop) hp
  exact hq i hi

theorem late_of (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (h : Moving (entropy ν) α p M C) : Late (entropy ν) α p M := by
  obtain ⟨D,hd,hx⟩ := Bound.pair hν
  have hc : 0 ≤ max D C := hd.trans (le_max_left _ _)
  refine ⟨1/16,2*max D C+1,1,by norm_num,by positivity,zero_lt_one,fun v hv => ?_⟩
  refine sequence_test fun t ht hp => ?_
  obtain ⟨τ,U,hm⟩ := h t ht hp
  have hu (u : ℝ) : pairLog (entropy ν) u - Probe.Straight.arm (entropy ν) v u ≤ max D C :=
    (sub_le_self _ (Probe.Straight.Edge.arm_bounds (Plane.strip hν) hv.1 u).1).trans
      ((hx u).2.trans (le_max_left _ _))
  have hb := transfer (U := U) (t := t ∘ τ) ha hv.1 hc (Solo.strip_weighted hν ha)
    (Prefix.secant hν ha hv.1) hu (by
      filter_upwards [hm] with s hs
      intro x ht'
      filter_upwards [hs x ht' v hv] with i hi
      exact hi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right D C) (exp_pos _).le)
        (rpow_nonneg hv.1.le _)))
  obtain ⟨i,hi⟩ := hb.exists
  exact ⟨τ i,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
