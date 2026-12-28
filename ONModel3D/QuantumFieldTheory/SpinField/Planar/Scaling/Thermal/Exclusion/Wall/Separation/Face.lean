module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Trace

/-! Passing from a face to a narrow volume window. For the charged
law it is enough to compare the discrepancy of one real colour.
The comparison may depend on the fixed face label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → I → ℝ} {Y : Ω' → I → ℝ}
  {T : Ω → J → ℝ} {T' : Ω' → J → ℝ}

theorem one_colour {U : ℕ → Ω → ℝ} {V : ℕ → Ω' → ℝ} {u : Ω → ℝ} {v : Ω' → ℝ}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (hu : Measurable u) (hv : Measurable v)
    (hp : TendstoInMeasure P U atTop u)
    (hc : ∃ C : ℝ≥0, ∀ᶠ i in atTop, Q.map (V i - v) ≤ C • P.map (U i - u)) :
    TendstoInMeasure Q V atTop v := by
  obtain ⟨C,hC⟩ := hc
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have ht := ((ENNReal.continuous_const_mul (ENNReal.coe_ne_top (r := C))).tendsto 0).comp
    ((tendstoInMeasure_iff_norm.mp hp) ε hε)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hC] with i hi
  have hm : MeasurableSet {z : ℝ | ε ≤ ‖z‖} :=
    measurableSet_le measurable_const measurable_id.norm
  have he := hi {z : ℝ | ε ≤ ‖z‖}
  rw [Measure.map_apply ((hV i).sub hv) hm, smul_apply,
    Measure.map_apply ((hU i).sub hu) hm] at he
  exact he

/-- A face law may be obtained by a separate limiting procedure or
with an absolutely continuous change of the far point. Only the
charged face marginal is compared here. -/
theorem face_singular [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {R : Measure (J → ℝ)}
    (hX : Measurable X) (hY : Measurable Y) (hT : Measurable T) (hT' : Measurable T')
    (hs : (P.map T).MutuallySingular R) (hr : Q.map T' ≪ R)
    (ha : ∀ j, ∃ a : ℕ → I,
      TendstoInMeasure P (fun n ω => X ω (a n)) atTop (fun ω => T ω j) ∧
      ∃ C : ℝ≥0, ∀ᶠ n in atTop, Q.map (fun ω => Y ω (a n) - T' ω j) ≤
        C • P.map (fun ω => X ω (a n) - T ω j)) :
    (P.map X).MutuallySingular (Q.map Y) := by
  have h : (P.map T).MutuallySingular (Q.map T') :=
    ⟨hs.nullSet, hs.measurableSet_nullSet, hs.measure_nullSet, hr hs.measure_compl_nullSet⟩
  refine trace_singular hX hY hT hT' h fun j => ?_
  obtain ⟨a,hp,hc⟩ := ha j
  exact ⟨a,hp,one_colour (fun n => (measurable_pi_apply (a n)).comp hX)
    (fun n => (measurable_pi_apply (a n)).comp hY) ((measurable_pi_apply j).comp hT)
    ((measurable_pi_apply j).comp hT') hp hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
