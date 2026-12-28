module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Reader

/-! Entrywise convergence of the private letter reports at a
magnetic cluster. The smeared field generating these reports is
the one defined on the original spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart

open Reference Critical MeasureTheory Filter Finset
open Recovery.Letter (Word)
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A] {U : Reader A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {N : ℕ}

def Regular (U : Reader A) : Prop := ∀ a, Continuous (fun ω => (U.law ω).mass a)

theorem Regular.read (h : Regular U) (i : Site) (a : A) :
    Continuous fun ω => (U.sensor.read ω i).mass a :=
  (h a).comp ((Reference.translate i).precomp ℝ).continuous

def likelihood (h : Regular U) (V : Finset Site) (v : ↥V → A) : Field 2 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => ∏ i : ↥V, (U.sensor.read ω i).mass (v i))
    (continuous_finsetProd _ fun i _ => h.read _ _) 1 fun ω => by
      let ht := Mixing.Private.array U.sensor V ω
      change ‖ht.mass v‖ ≤ 1
      rw [Real.norm_of_nonneg (ht.positive v).le]
      exact ht.le_one v

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type} {l : Filter ι} {m : ι → FieldLaw 2} {R : ι → ℕ}

theorem Regular.weak (h : Regular U) (hm : Tendsto m l (𝓝 μ))
    (V : Finset Site) (v : ↥V → A) :
    Tendsto (fun i => entries (U.sensor.draw (m i)) V v) l (𝓝 (entries (U.sensor.draw μ) V v)) := by
  simp only [Sensor.draw_entries]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm (likelihood h V v)

theorem sensor_mass (h : Tight U) (hS : IsRawField S) (L : ℕ) (v : Word A N) :
    (sensor h hS z L).mass ν v =
      entries (U.sensor.draw (law ν S z (mesh L))) (box N) v := by
  have hm : Measurable fun ω => ∏ i : ↥(box N), (U.sensor.read ω i).mass (v i) :=
    Finset.measurable_prod _ fun i _ => U.sensor.measurable _ _
  rw [Sensor.draw_entries,law,ProbabilityMeasure.toMeasure_map,
    integral_map (lattice_scaled hS z (mesh L)).1.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem Regular.samples (h : Regular U) (hu : Tight U) (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S z (mesh (R i))) l (𝓝 μ)) :
    Samples l ν (fun i => sensor hu hS z (R i)) (U.sensor.draw μ) := by
  intro N v
  simp only [sensor_mass]
  exact h.weak hl _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart
