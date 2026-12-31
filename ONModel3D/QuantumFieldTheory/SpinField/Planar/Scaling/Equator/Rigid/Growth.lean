module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Box
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict power bounds before stationarity. The two inequalities and
the reference value use the same charge-two history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Threshold
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
  {n : ℕ → ℕ} {η δ A : ℝ}

def factor (ν : State) (S : LatticeFamily) (p : RealTest) (r : ℕ) (hr : 0 < r) :=
  (probeUnit ν S p (reciprocal r hr)).val ^ 2

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ (m : ℕ → ℕ) (hm : ∀ j, 0 < m j),
      Tendsto m atTop atTop → ∀ᶠ j in atTop,
        l ≤ factor ν S p (m j) (hm j) * boxDensity ν (m j) ∧
        factor ν S p (m j) (hm j) * boxDensity ν (m j) ≤ u := by
  obtain ⟨l, u, hl, hu, h⟩ := Law.reciprocal_comparison hν hS hp
  refine ⟨u⁻¹, l⁻¹, inv_pos.mpr hu, inv_pos.mpr hl, fun m hm ht => ?_⟩
  filter_upwards [h m hm ht] with j hj
  obtain ⟨hb, h₁, h₂⟩ := hj
  have hn : 0 < (m j : ℝ) := Nat.cast_pos.mpr (hm j)
  simp only [factor, probeUnit, dite_eq_left hb, boxDensity]
  constructor
  · field_simp
    linarith only [h₂]
  · field_simp
    linarith only [h₁]

theorem tendsto_axial (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hn : ∀ j, 0 < n j) (ht : Tendsto n atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p)
      (reciprocal (n j) (hn j))) atTop (𝓝 μ))
    {m : ℕ → ℕ} {r : ℝ} (hr : 0 < r) (hm : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 r)) :
    Tendsto (fun j => factor ν S p (n j) (hn j) * axial ν (m j)) atTop (𝓝 (2 * line μ r)) := by
  let a := fun j => reciprocal (n j) (hn j)
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hpos : Tendsto (fun j => (a j).val * m j) atTop (𝓝 r) := by
    simpa only [a, reciprocal, div_eq_inv_mul] using hm
  have hz : Tendsto (fun j => Stress.position (a j) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun j => ?_
    funext i
    simp [Stress.position]
  simpa only [factor, axial, sub_zero, line, a, axisPoint] using!
    Magnetic.twoPoint_limit hν hS hp ha hl (axis_ne hr)
      (Thermal.Reheat.position_axis hpos) hz

structure Growth (ν : State) (η : ℝ) : Prop where
  gap : 0 < η
  small : η ≤ 1 / 8
  anchor : ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 1 ≤ r → c * boxDensity ν r ≤ axial ν r
  powers : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
    c * ((R : ℝ) / r) ^ (1 + η) * axial ν R ≤ axial ν r ∧
    axial ν r ≤ C * ((R : ℝ) / r) ^ (3 / 2 - η) * axial ν R

theorem growth_of_history (hν : IsFreeBoundaryState betaChi ν) (hδ : 0 < δ) (hA : 1 ≤ A)
    (hg : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) δ A (2 ^ j)) :
    ∃ η : ℝ, Growth ν η := by
  obtain ⟨e, B, C, he, he', hB, hC, hl, hu⟩ :=
    Record.Axis.both_of_charge_history hν hδ hA hg
  have hp : 1 ≤ 3 / 2 + e := by linarith
  refine ⟨e, he, he', ?_, ?_⟩
  · simpa only [one_mul] using Record.Axis.density_lower hν hp hB hl 1
  · simpa only [show 3 - (2 - e) = 1 + e by ring,
      show 3 - (3/2 + e) = 3/2 - e by ring] using Record.Axis.axial_powers hν hp hB hC hl hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
