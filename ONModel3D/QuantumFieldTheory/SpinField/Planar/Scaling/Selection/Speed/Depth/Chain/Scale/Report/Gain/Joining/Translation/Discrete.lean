module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Sum
import Mathlib.MeasureTheory.Measure.Tilted

/-! Fix the entire weighted zone before taking the lattice limit. The outer limit is taken only after the real positive tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect

variable {A : Type} [MeasurableSpace A] {T : ℕ → Tilt A} {t : ℝ}
    {p q : ℕ × ℕ → Letters A}

def Approximates (T : ℕ → Tilt A) (p : ℕ × ℕ → Letters A) : Prop :=
  ∀ V : Finset Site, ∀ᶠ m in atTop, ∀ y : ↥(V ∪ (T m).zone) → A,
    Tendsto (fun j => entries (p (m,j)) (V ∪ (T m).zone) y) atTop
      (𝓝 (entries (T m).base (V ∪ (T m).zone) y))

def Tilted (T : ℕ → Tilt A) (p q : ℕ × ℕ → Letters A) (t : ℝ) : Prop :=
  ∀ᶠ m in atTop, ∀ᶠ j in atTop,
    (q (m,j)).toMeasure = (p (m,j)).toMeasure.tilted (fun w => Real.log (weight (T m) t w))

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

theorem finite_mean {V : Finset Site} {f : Test A} (hf : DependsOn f (V : Set Site))
    {r : ℕ → Letters A} {u : Letters A}
    (h : ∀ y, Tendsto (fun j => entries (r j) V y) atTop (𝓝 (entries u V y))) :
    Tendsto (fun j => expect (r j) f) atTop (𝓝 (expect u f)) := by
  obtain ⟨F,hF⟩ := Carrier.Spin.read_word hf
  simp only [expect_word hF,Meet.Mixing.mean]
  exact tendsto_finsetSum _ fun y _ => (h y).mul_const _

theorem Approximates.reports (h : Approximates T p) (ht : Tilted T p q t)
    (hp : ∀ᶠ m in atTop, Positive (T m) t) : Reports T q t := by
  intro V f hf
  filter_upwards [h V,ht,hp] with m hm hn he
  let g := weight (T m) t
  have hu : DependsOn g (↑(V ∪ (T m).zone) : Set Site) :=
    (weight_support _ _).mono (coe_subset.mpr subset_union_right)
  have hv : DependsOn (g*f) (↑(V ∪ (T m).zone) : Set Site) := by
    intro x y hxy
    exact congrArg₂ (· * ·) (hu hxy) (hf.support (fun i hi => hxy i (mem_union_left _ hi)))
  rw [he.mean]
  have ha := finite_mean (r := fun j => p (m,j)) (u := (T m).base) hv hm
  have hb := finite_mean (r := fun j => p (m,j)) (u := (T m).base) hu hm
  refine (ha.div hb (he.partition _).ne').congr' ?_
  filter_upwards [hn] with j hj
  simp only [expect,hj,he.tilted]
  rfl

theorem tilted_of_joint {Ω : ℕ × ℕ → Type} [∀ i, MeasurableSpace (Ω i)]
    (e : ∀ i, Seed.Experiment A (Ω i)) (ν : ∀ i, Measure (Ω i))
    (hb : ∀ i, (p i).toMeasure = (ν i).map (e i).report)
    (he : ∀ᶠ m in atTop, ∀ᶠ j in atTop, (e (m,j)).μ.toMeasure =
      (ν (m,j)).tilted (fun ω => Real.log (weight (T m) t ((e (m,j)).report ω)))) :
    Tilted T p (fun i => Experiment.reports (e i)) t := by
  filter_upwards [he] with m hm
  filter_upwards [hm] with j hj
  rw [Experiment.reports,ProbabilityMeasure.toMeasure_map,hj,hb]
  exact map_tilt _ (Experiment.measurable _) (Carrier.Spin.word_measurable (weight_support _ _)).log

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
