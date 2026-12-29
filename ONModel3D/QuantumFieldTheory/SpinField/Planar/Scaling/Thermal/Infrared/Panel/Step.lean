module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Location
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Two records at a fixed positive separation

The gate of the report uses radius four in mesh units. The
magnetic observation uses radius twenty-four. The realization
keeps both radii within the same growth window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def Step (ν : ℕ → ProbabilityMeasure Ω) (a : ℕ → Spacing) : Prop :=
  ∃ d, ∀ᶠ i in atTop,
    Screen.Exchange (ν i) d (radius (a i)) ∧ Screen.End (ν i) d (radius (a i))

def inner (a : ℕ → Spacing) (i : ℕ) := box ⌊(a i).val⁻¹⌋₊

def outer (a : ℕ → Spacing) (R : ℕ → ℕ) (i : ℕ) :=
  box (R i) \ box (16 * ⌊(a i).val⁻¹⌋₊)

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {η c C : ℝ}

theorem mass_bound (h : Reheat.Realization S b a z P) (hg : Reheat.Growth η c C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i : ℕ in atTop,
      0 < mass (XY.freeState (b i)) (a i) ∧
      0 < Planar.Recovery.Panel.mass (XY.freeState (b i)) (a i) ∧
      Planar.Recovery.Panel.mass (XY.freeState (b i)) (a i) ≤
        D * mass (XY.freeState (b i)) (a i) := by
  refine ⟨|C| * (6:ℝ) ^ (2 - η) + 1,by positivity,?_⟩
  have ha := NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine
  have ht := Planar.Recovery.Layer.grows.comp ha
  have hu := h.mass.eventually_le_const (show 0 < (48:ℝ)⁻¹ by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hu,
    Tendsto.eventually_le_const zero_lt_one h.fine] with i hi hcut ha
  let r := radius (a i)
  have hr : 1 ≤ r := by
    change 1 ≤ ⌈(a i).val⁻¹⌉₊ at hi
    change 1 ≤ 4 * ⌈(a i).val⁻¹⌉₊
    omega
  have hR : (r:ℝ) ≤ 8 * (a i).val⁻¹ := by
    unfold r radius
    push_cast
    have hp := (a i).property
    have h₁ : 1 ≤ (a i).val⁻¹ := one_le_inv₀ hp |>.mpr ha
    linarith only [h₁,Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)]
  have hm : (↑(6*r:ℕ):ℝ) * m (b i) ≤ 1 := by
    push_cast
    have ht := mul_le_mul_of_nonneg_right hR (m_nonneg (Length.in_band (b i).property))
    change (a i).val⁻¹ * m (b i) ≤ (48:ℝ)⁻¹ at hcut
    linarith only [ht,hcut]
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hv := (hg (b i) (b i).property r (6*r) hr (by omega) hm).2
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hr'.ne'] at hv
  have hn := (Active.band (b i)).boxSum_pos
  refine ⟨hn _,hn _,?_⟩
  have hp : 0 < boxSum (XY.freeState (b i)) r := hn _
  change boxSum _ (2*(3*r)) ≤ _ * boxSum _ r
  rw [← mul_assoc,show 2*3 = (6:ℕ) by decide]
  refine hv.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem step (h : Reheat.Realization S b a z P) (hg : Reheat.Growth η c C)
    (hh : Step (fun i => XY.freeState (b i)) a) (R : ℕ → ℕ) :
    Measured (fun i => XY.freeState (b i)) a (inner a) (outer a R) := by
  obtain ⟨d,hd⟩ := hh
  refine (Screen.annulus (NonGaussian.Ratio.tendsto_atBot_of_vanishing h.fine) ?_ hd).measured (mass_bound h hg)
  exact Eventually.of_forall fun _ => ⟨Finset.Subset.refl _,Finset.sdiff_disjoint⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
