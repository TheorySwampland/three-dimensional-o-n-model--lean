module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis

/-! The real-axis calibration can be checked directly on the first
coefficients of the word expansion. It is independent of the chosen
family of samples realizing those coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Experiment

open Reference Filter Module MvPowerSeries
open scoped Topology RealInnerProductSpace

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {D : Detector A E}
    {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (h : Experiment K b D p q)

theorem tested_iff (v : ι → Y) (word : (↥D.sites → A) → Y) :
    h.Tested v word ↔
      ∀ x j, constantCoeff (pderiv j (p ⟨D.sites,x⟩)) = ⟪word x,v j⟫ := by
  let := h.nonempty
  have ha (x) (j : ι) := h.before ⟨D.sites,x⟩ (Finsupp.single j 1)
  simp_rw [first_read] at ha
  exact ⟨fun ht x j => tendsto_nhds_unique (ha x j) (ht x j),
    fun he x j => by rw [← he]; exact ha x j⟩

variable [DecidableEq ι]

theorem normalized_iff : h.Normalized ↔
    ∀ i j : ι, constantCoeff (pderiv j (column b D _ p i)) = if j = i then 1 else 0 := by
  let := h.nonempty
  have ha (i j : ι) := h.before.column b D i (Finsupp.single j 1)
  simp_rw [first_read] at ha
  exact ⟨fun ht i j => tendsto_nhds_unique (ha i j) (ht i j),
    fun he i j => by rw [← he]; exact ha i j⟩

theorem normalized_of_column (t : ι → ℝ)
    (hx : ∀ i, column b D _ p i = C (t i) + X i) : h.Normalized := by
  apply h.normalized_iff.mpr
  intro i j
  rw [← first_read,hx,map_add,coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
    zero_add,coeff_index_single_X]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Experiment
