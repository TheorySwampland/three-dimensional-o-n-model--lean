module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Whole
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import Mathlib.Algebra.Order.Floor.Semifield

/-! A positive axial observation obtained from a heated box. In a
vanishing-mass sequence the double box is always inside the same
temperature window. This avoids any scaling assumption on the
critical law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open NonGaussian.Threshold (boxDensity)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {η c C β ε d : ℝ} {R : ℕ}

private theorem density_lower (hν : IsFreeBoundaryState betaChi ν)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hR : 0 < R)
    (h : ε ≤ ∫ σ, Dose.window ν R σ ∂(XY.freeState β).toMeasure) :
    ε / (27 * 8) * boxDensity ν R ≤ boxDensity (XY.freeState β) (2 * R) := by
  have hm := Dose.mass_lower hν (free_regular hβ) hR h
  simp only [boxDensity, Nat.cast_mul, Nat.cast_two, mul_pow]
  rw [← mul_div_assoc, ← div_div _ ((2 : ℝ)^3)]
  exact div_le_div_of_nonneg_right (by linarith only [hm]) (by positivity)

/-- A single fixed window suffices. The radius where the axial
correlation is read can be the radius of the window itself. -/
theorem Growth.anchor (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q) (hu : Tendsto u atTop atTop)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    {hu' : ∀ i, 0 < u i} {a : ℕ} (ha : 0 < a) (hε : 0 < ε)
    (h : ∀ᶠ i in atTop, ε ≤ ∫ σ, Dose.window ν (u i / a) σ ∂(row T q (u i)).toMeasure) :
    Anchor ν S p T q u hu' := by
  obtain ⟨n, d, hn, hd, hden⟩ := hg.density hη hc
  obtain ⟨b, hb, hprobe⟩ := Dose.probe_density hν hS hp
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hC := slidingConstant_pos
  refine ⟨(a : ℝ)⁻¹, by positivity, d * (ε / (27 * 8)) * (b / slidingConstant),
    by positivity, ?_⟩
  filter_upwards [hu.eventually hprobe, h, eventually_band hT hq hu, eventually_short hT hq hu hz 2,
    ((Nat.tendsto_div_const_atTop ha.ne').comp hu).eventually_ge_atTop n]
    with i hi hw hβ hm hr
  have hr' : 0 < u i / a := hn.trans hr
  have h₂ : u i / a ≤ 2 * (u i / a) := by omega
  have hle := (Long.Outward.density_multiple hν hr' (Nat.div_le_self _ _))
  have hax := hden _ hβ _ (hr.trans h₂) (hm _ (by
    rw [Nat.cast_mul, Nat.cast_two]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_self ..)) two_pos.le))
  have h₁ := Length.in_band hβ
  have hd' := density_lower hν h₁ hr' hw
  have hax' := ((mul_le_mul_of_nonneg_left hd' hd.le).trans hax).trans
    ((free_regular h₁).axial_antitone h₂)
  have hs := sq_nonneg (probeUnit ν S p (reciprocal (u i) (hu' i))).val
  rw [value, row, inv_mul_eq_div, Nat.floor_div_eq_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hax' hs)
  rw [← mul_assoc d, mul_left_comm _ (d * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hC, mul_assoc, mul_comm _ slidingConstant]
  exact (hi (hu' i)).trans (mul_le_mul_of_nonneg_left hle hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
