module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Error
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One physical width works for every refinement. The mass error
vanishes independently of the displacement error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p f : RealTest}
    {a b C ε : ℝ} {n : ℕ} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}

private theorem radii {r l : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hr : r = ⌊a*(n:ℝ)⌋₊) (hl : l = ⌊b*(n:ℝ)⌋₊)
    (hb' : 64 * b ≤ a) (hr' : 1 ≤ r) :
    32*l ≤ r ∧ (l:ℝ)/r ≤ 2*b/a := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₁ : (l : ℝ) ≤ b * n := hl ▸ Nat.floor_le (by positivity)
  have h₂ : a * n < (r:ℝ) + 1 := hr ▸ Nat.lt_floor_add_one _
  have h₃ : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have h₄ : a * n ≤ 2*(r:ℝ) := by linarith only [h₂,h₃]
  constructor
  · have h₅ := mul_le_mul_of_nonneg_right hb' hn'.le
    exact_mod_cast (show 32 * (l:ℝ) ≤ (r:ℝ) by linarith only [h₁,h₄,h₅])
  rw [div_le_div_iff₀ (by positivity : 0 < (r:ℝ)) ha]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left h₄ hb.le]

theorem small_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Current.BoundedTwist) (ha : 0 < a) (hε : 0 < ε) :
    ∃ b > (0:ℝ), b < a/2 ∧ ∀ f : RealTest, IsUnitBumpAt f 0 b →
      ∀ (u : ℕ → ℕ), StrictMono u → ∀ (hu : ∀ i, 0 < u i) (c : Fin 2),
      ∀ᶠ i in atTop, prediction (spin ν S p (u i) (hu i) c -
        window ν S p (u i) (hu i) f c) ⌊a*(u i:ℝ)⌋₊ ≤ ε/2 := by
  obtain ⟨C,hC,hprice⟩ := prices hν hS hp ht ha
  let b := min (a / 64) (ε * a / (16*C))
  have hb : 0 < b := by unfold b; positivity
  have h₁ : b ≤ a / 64 := min_le_left _ _
  have h₂ : b ≤ ε * a / (16*C) := min_le_right _ _
  have h₃ : C * (2*b/a) ≤ ε/8 := by
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < 16*C)).mp h₂]
  refine ⟨b,hb,by linarith only [h₁,ha],?_⟩
  intro f hf u hu' hu c
  have hm := mass_limit (hu := hu) hf hu'
  have hm' := ((tendsto_const_nhds (x := (1:ℝ))).sub hm).abs.mul_const C
  have hn : 0 < ε/4 := by positivity
  rw [sub_self, abs_zero, zero_mul] at hm'
  filter_upwards [hu'.tendsto_atTop.eventually hprice,
      hm.eventually_le_const (by norm_num : (1:ℝ) < 2),
      hm'.eventually_le_const hn,
      (floor_large hu'.tendsto_atTop ha).eventually_ge_atTop 1,
      (floor_large hu'.tendsto_atTop hb).eventually_ge_atTop 1] with i hp' hm₁ hm₂ hr hl
  obtain ⟨ht',hv⟩ := radii ha hb (hu i) rfl rfl (by linarith only [h₁]) hr
  obtain ⟨ho,hd⟩ := hp' (hu i) c
  have hw := error hS hf (hu i) c rfl ho (hd _ hl ht')
  refine hw.trans ?_
  have hx : 0 ≤ C * ((⌊b*(u i:ℝ)⌋₊:ℝ) / ⌊a*(u i:ℝ)⌋₊) := by positivity
  have hz := (mul_le_mul_of_nonneg_left hv hC.le).trans h₃
  change |1 - mass f (reciprocal (u i) (hu i))| * C ≤ ε/4 at hm₂
  linarith only [hm₂, mul_le_mul_of_nonneg_right hm₁ hx, hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
