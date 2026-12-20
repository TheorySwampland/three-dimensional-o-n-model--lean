module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Perpendicular
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.LineWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PrekopaLeindler

/-! The volume of the section perpendicular to a chord is log-concave
in the axial parameter. This includes zero-dimensional sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}
open scoped ENNReal
open Multi

theorem geometric_volume {A B C : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hC : IsCompact C) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1)
    (hm : ∀ x ∈ A, ∀ y ∈ B, a • x + b • y ∈ C) :
    volume.real A ^ a * volume.real B ^ b ≤ volume.real C := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have hpl : Prekopa.HasPrekopaLeindler (volume : Measure E) :=
    Prekopa.HasPrekopaLeindler.of_measurePreserving e.toLinearEquiv e.measurePreserving
      e.symm.continuous.measurable (Prekopa.hasPrekopaLeindler_euclideanSpace _)
  have h := hpl a b ha hb hs (A.indicator 1) (B.indicator 1) (C.indicator 1)
    (measurable_one.indicator hA.measurableSet) (measurable_one.indicator hB.measurableSet)
    (measurable_one.indicator hC.measurableSet) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · simp [hx,hy,hm x hx y hy]
        · simp [hy,ENNReal.zero_rpow_of_pos hb]
      · simp [hx,ENNReal.zero_rpow_of_pos ha])
  rw [lintegral_indicator_one hA.measurableSet,lintegral_indicator_one hB.measurableSet,
    lintegral_indicator_one hC.measurableSet] at h
  rw [Measure.real,Measure.real,Measure.real,ENNReal.toReal_rpow,ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hC.measure_lt_top.ne h

namespace Chord

variable (c : Chord E)

def density (K : Set E) (u : ℝ) := c.width K (c.height u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem height_affine (u v a b : ℝ) (hs : a + b = 1) :
    c.height (a*u + b*v) = a*c.height u + b*c.height v := by
  unfold height
  linear_combination -c.radius * hs

theorem density_geometric (hk : Body K) (u v : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : a + b = 1) :
    c.density K u ^ a * c.density K v ^ b ≤ c.density K (a*u + b*v) := by
  rcases ha.eq_or_lt with h|ha
  · subst a
    simp at hs
    simp [hs]
  rcases hb.eq_or_lt with h|hb
  · subst b
    simp at hs
    simp [hs]
  unfold density
  rw [c.height_affine u v a b hs]
  apply geometric_volume (c.fiber_compact hk.compact _) (c.fiber_compact hk.compact _)
    (c.fiber_compact hk.compact _) ha hb hs
  intro x hx y hy
  have he := hk.convex (show c.combine (c.height u,x) ∈ K from hx)
    (show c.combine (c.height v,y) ∈ K from hy) ha.le hb.le hs
  change c.combine (_,a • x + b • y) ∈ K
  simpa only [combine,Submodule.coe_add,Submodule.coe_smul,add_smul,
    smul_add,smul_smul,add_add_add_comm] using he

theorem density_concave (hk : Body K) :
    ConcaveOn ℝ (positivePart (c.density K)) (fun u => Real.log (c.density K u)) := by
  constructor
  · intro u hu v hv a b ha hb hs
    exact ⟨convex_Icc (0:ℝ) 1 hu.1 hv.1 ha hb hs,
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hu.2 a) (Real.rpow_pos_of_pos hv.2 b))
        (c.density_geometric hk u v ha hb hs)⟩
  · intro u hu v hv a b ha hb hs
    have hu' := Real.rpow_pos_of_pos hu.2 a
    have hv' := Real.rpow_pos_of_pos hv.2 b
    have h := Real.log_le_log (mul_pos hu' hv') (c.density_geometric hk u v ha hb hs)
    rw [Real.log_mul hu'.ne' hv'.ne',Real.log_rpow hu.2,Real.log_rpow hv.2] at h
    exact h

end Chord

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
