module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Restore

/-! Identify each frozen forecast from its raw integral on the
corresponding single-report fiber. The common marker scale cancels
against the scale of the same reference pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory Real
open Meet.Mixing (mean)
open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Letters A)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {o : Ω → Record Y w A} {u : Index w → ℝ} {f : Index w → Ω → ℝ} {d : ℝ}
local notation "V" => sites K Y w
local notation "T" => panel K Y m w
local notation "P" => mean p V

abbrev observedAt (o : Ω → Record Y w A) (i : Index w) :=
  MeasurableSpace.comap (fun x => o x i) ⊤

structure Fibers (μ : Measure Ω) (o : Ω → Record Y w A) (f : Index w → Ω → ℝ)
    (u : Index w → ℝ) (d : ℝ) : Prop where
  scale : 0 < d
  full : ∀ v, MeasurableSet {x | o x = v}
  law : ∀ v, μ.real {x | o x = v} = P (joint K Y w v)
  pair : ∀ i, P (reference K Y m w i) = d^2 * u i
  mass : ∀ i z, μ.real {x | o x i = z} = P (singleDraw K Y w i z)
  marked : ∀ i z, P (fun y => singleDraw K Y w i z y * marker K Y m w i y) =
    d * (∫ x in {x | o x i = z}, f i x ∂μ)

variable {K Y m w p}

theorem Fibers.positive (h : Fibers K Y m w p μ o f u d) (hu : ∀ i, 0 < u i) :
    (T).Positive P := by
  apply positive_panel
  intro i
  rw [h.pair]
  exact mul_pos (pow_pos h.scale _) (hu _)

omit [MeasurableSingletonClass A] in
theorem Fibers.record (h : Fibers K Y m w p μ o f u d) (hp : (T).Positive P) :
    Meet.Marker.Record μ (frozen T P hp) o :=
  ⟨Filter.Eventually.of_forall fun x => mem_univ (o x),fun v _ => h.full v,fun v _ => h.law v⟩

theorem Fibers.observation (h : Fibers K Y m w p μ o f u d)
    (hp : (T).Positive P) (hu : ∀ i, 0 < u i) :
    Meet.Calibration.Observed μ (frozen T P hp) o (observedAt Y w o) f u := by
  intro i _
  change Index w at i
  let v (z : Output Y w A i) :=
    P (fun y => singleDraw K Y w i z y * marker K Y m w i y) /
      (P (singleDraw K Y w i z) * √(P (reference K Y m w i)))
  refine ⟨Output Y w A i,inferInstance,(fun x => o x i),v,rfl,?_,?_⟩
  · filter_upwards with x
    exact frozen_score T P hp (o x) i
  intro z
  have hm := mean_positive p (fun x => (draw K Y w i x).positive z)
  change 0 < P (singleDraw K Y w i z) at hm
  have hd := h.scale
  have hz := sqrt_pos.mpr (hu i)
  dsimp only [v]
  rw [h.marked i z,h.pair i,h.mass i z,sqrt_mul (sq_nonneg _),sqrt_sq hd.le]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
