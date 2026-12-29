module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Sample

/-! Only stresses in the chosen open region enter the calculation.
Extend a table by zero outside the region. The cutoff kills the integrand
near each collision, so continuity elsewhere suffices for measurability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open Delete.Exterior.Packing (sites_cons radius radius_pos Admits addOne History Active)
open Delete.Exterior.Packing renaming sites → insertionSites
open scoped Topology Classical

variable {E J ι : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype J] {U : Ultrafilter ι} {A : Set E} {c t δ : ℝ}
    {F : Slots E J → ℝ → ι → ℝ} {s : Slots E J}
    {μ : Measure E} {V : E → Matrix3} {L : TensorRead E J}

def Within (A : Set E) (s : Slots E J) : Prop := ∀ y ∈ insertionSites s, y ∈ A

def table (U : Ultrafilter ι) (A : Set E) (F : Slots E J → ℝ → ι → ℝ)
    (s : Slots E J) (t : ℝ) :=
  if Within A s then limUnder (U : Filter ι) (F s t) else 0

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Fintype J] in
theorem Within.push (hs : Within A s) {y : E} (hy : y ∈ A) (j : J) :
    Within A ((y,j)::s) := by
  intro z hz
  rw [sites_cons,Finset.mem_insert] at hz
  exact hz.elim (fun e => e.symm ▸ hy) (hs z)

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [Fintype J] in
theorem table_outside (hs : ¬ Within A s) (U : Ultrafilter ι)
    (F : Slots E J → ℝ → ι → ℝ) (t : ℝ) (y : E) (j : J) :
    table U A F ((y,j)::s) t = 0 := by
  refine ite_eq_right fun h => hs (fun z hz => h z ?_)
  rw [sites_cons,Finset.mem_insert]
  exact Or.inr hz

structure SmoothKernel (A : Set E) (c δ : ℝ) (V : E → Matrix3)
    (L : TensorRead E J) : Prop where
  bounded : ∀ s, History c s → ∀ a : ℝ, |a| ≤ 1 → ∀ y ∈ A,
    (∑ j, |transport V L s a y j|) ≤ δ
  vanish : ∀ s, History c s → ∀ a : ℝ, ∀ y, ¬ Admits c (insertionSites s) y →
    ∀ j, transport V L s a y j = 0
  regular : ∀ s, History c s → ∀ a : ℝ, ∀ j, Continuous (fun y => transport V L s a y j)

omit [BorelSpace E] in
theorem SmoothKernel.active (h : SmoothKernel A c δ V L) (ha : MeasurableSet A)
    (hs : History c s) (a : ℝ) (hu : |a| ≤ 1) :
    Active (μ.restrict A) c δ s (transport V L s a) := by
  filter_upwards [ae_restrict_mem ha] with y hy
  exact ⟨h.bounded s hs a hu y hy,h.vanish s hs a y⟩

theorem SmoothKernel.measured (h : SmoothKernel A c δ V L) (ha : MeasurableSet A)
    (hc : 0 < c) (hs : History c s)
    (hf : Within A s → ∀ j, ∀ y ∈ A, y ∉ insertionSites s →
      ContinuousAt (fun z => limUnder (U : Filter ι) (F ((z,j)::s) t)) y) (d : Fin 3) :
    AEStronglyMeasurable (addOne (table U A F) s t (matrixCoefficients V L s d))
      (μ.restrict A) := by
  by_cases hw : Within A s
  · let G := fun q u => limUnder (U : Filter ι) (F q u)
    have he : ContinuousOn (addOne G s t (matrixCoefficients V L s d)) A := by
      intro y hy
      apply ContinuousAt.continuousWithinAt
      by_cases hm : y ∈ insertionSites s
      · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Metric.ball_mem_nhds y (mul_pos hc (radius_pos (insertionSites s) y))] with z hz
        have hn : ¬ Admits c (insertionSites s) z := fun e => (Metric.mem_ball.mp hz).not_ge (e y hm)
        have hz' (j) : matrixCoefficients V L s d z j = 0 := by
          have h₀ := h.vanish s hs 0 z hn j
          have h₁ := h.vanish s hs 1 z hn j
          have h₂ := h.vanish s hs (-1) z hn j
          simp [transport] at h₀ h₁ h₂
          fin_cases d <;> simp [matrixCoefficients,adjCoeff,sub_eq_add_neg,h₀,h₁,h₂]
        simp [addOne,hz']
      exact tendsto_finsetSum Finset.univ fun j _ =>
        ((matrix_continuous (h.regular s hs 0) (h.regular s hs 1)
          (h.regular s hs (-1)) d j).continuousAt.smul (hf hw j y hy hm)).tendsto
    refine (he.aestronglyMeasurable ha).congr ?_
    filter_upwards [ae_restrict_mem ha] with y hy
    simp [addOne,table,hw.push hy,G]
  have hz : addOne (table U A F) s t (matrixCoefficients V L s d) = fun _ => (0:ℝ) := by
    funext y
    simp [addOne,table_outside hw]
  rw [hz]
  exact aestronglyMeasurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
