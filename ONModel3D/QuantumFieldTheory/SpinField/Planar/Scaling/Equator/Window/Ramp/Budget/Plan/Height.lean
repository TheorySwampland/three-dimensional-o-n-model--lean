module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Precision
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! The joining panel can be chosen at one height for the entire
public experiment. Its support is the predetermined trial region.
Only the finite draw, and not the continuous height, is then retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U W : Finset Site} {p : ℕ}

def panel (W : Finset Site) (s : ℝ) : Panel :=
  ⟨W,fun _ => (1+s) * precision t.α ν R t.r⟩

theorem precision_le : precision t.α ν R t.r ≤ N := by
  have hn := t.resolution.large.trans_eq t.ratio.symm
  rw [precision_eq t.resolution.growth.free t.α t.resolution.inner hn,t.ratio]
  exact Real.rpow_le_self_of_one_le t.size.one t.stop.m_bound.2

theorem fits (hp : 2 ≤ p) (hn : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (t.panel W s).Fits W (N^p) := by
  have h := precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  have hj : 0 ≤ 1+s := add_nonneg zero_le_one hs.1
  refine ⟨Subset.refl _,fun _ _ => ⟨mul_nonneg hj h.le,?_⟩⟩
  refine (mul_le_mul (by linarith [hs.2] : 1+s ≤ N) t.precision_le h.le t.size.base.le).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ t.size.one hp

def average (U W : Finset Site) (F : Panel → Finset Site → ℝ) :=
  ∫⁻ s in Set.Icc (0:ℝ) 1, ∫⁻ ω, ENNReal.ofReal (F (t.panel W s) (t.A U ω))
    ∂(t.law U).toMeasure

theorem select (hp : 2 ≤ p) (hn : 2 ≤ N) (F : Panel → Finset Site → ℝ)
    (hf : ∀ (Y : Panel) (ω : t.Ω U), 0 ≤ F Y (t.A U ω)) {z : ℝ} (hz : 0 < z)
    (h : t.average U W F ≤ ENNReal.ofReal (z/2)) :
    ∃ Y : Panel, Y.Fits W (N^p) ∧
      (∫ ω, F Y (t.A U ω) ∂(t.law U).toMeasure) ≤ z := by
  by_contra! he
  have ha : (∫⁻ _s in Set.Icc (0:ℝ) 1, ENNReal.ofReal z) ≤ t.average U W F := by
    refine setLIntegral_mono' measurableSet_Icc (fun s hs => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ (hf (t.panel W s)))]
    exact ENNReal.ofReal_le_ofReal (he _ (t.fits hp hn hs)).le
  rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one] at ha
  exact (ENNReal.ofReal_lt_ofReal_iff hz).mpr (half_lt_self hz) |>.not_ge (ha.trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
