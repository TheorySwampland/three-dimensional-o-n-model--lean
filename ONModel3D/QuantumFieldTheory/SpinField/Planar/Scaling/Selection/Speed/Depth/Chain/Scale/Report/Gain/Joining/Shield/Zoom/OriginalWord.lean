module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! A bounded field representative of every separated point word
simultaneously reproduces all continuous exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel Measured)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous)
open Stress (position)
open Network.Mobius.Table (Mesh dilate_unit)
open Critical.Interaction (UnitTwoPoint)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Construction.Visible.Endpoint (hole hole_subset)
open Network.Mobius.Table (position_sub)
variable {a : ℕ → Spacing} {r : Fin n → Spacing} {x : Fin n → Point 2}
    {o : ℕ → Fin n → Site} {U : Ultrafilter ℕ}

open Equator.Rigid (normalizedLaw axialUnit_limit Growth)
open Recovery.Strong.Magnetic (local_lattice)

theorem real_words (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ},
      IsRawField S → p ≠ 0 → Measured ν S p → Q ∈ clusterLaws ν S p →
      UnitTwoPoint (normalizedKernel Q) Δ →
      ∀ {a : ℕ → Spacing}, Vanishing a →
      Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q) →
      ∀ {n : ℕ} {x : Fin n → Point 2} {o : ℕ → Fin n → Site}
        {r : Fin n → Spacing} {O : Set (Point 2)} {U : Ultrafilter ℕ},
      (U : Filter ℕ) ≤ atTop →
      (∀ j, Tendsto (fun k => position (a k) (o k j)) atTop (𝓝 (x j))) →
      (Pairwise fun i j => 2 * ((r i).val + (r j).val) ≤ dist (x i) (x j)) →
      (∀ i y, y ∈ O → 2 * (r i).val ≤ dist y (x i)) →
      ∀ d : Fin n → Fin 2, ∃ v : Field 2 → ℝ, Measurable v ∧ (∀ ω, |v ω| ≤ K^n) ∧
        ∀ Y ∈ views O, Tendsto
          (response ν S (axialUnit hν) a (legWord hν a Δ r o d) Y) (U : Filter ℕ)
          (𝓝 (∫ ω, Y ω * v ω ∂(normalizedLaw Q).toMeasure)) := by
  obtain ⟨K,hK,hb⟩ := point_bound hν
  refine ⟨K,hK,?_⟩
  intro S p Q Δ hS hp hw hQ hU a ha hl n x o r O U hu hx hd he d
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  have hf := (axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)).1
  refine Guard.density hS hf hu (legWord_bounded hν a Δ r o d) ?_ (pow_nonneg hK.le _)
  intro Y hY
  have hm := hY.2.1
  filter_upwards [cells_away ha hx hd he,
    eventually_all.mpr fun i => hb hS hp hw hQ hU ha hl (r i)] with k hk hbk
  refine guard_at hν k d (fun i => hbk i (o k i) (d i)) hk.1
    (bounded_project hS (axialUnit hν) (a k) hY) ?_
  intro i σ η
  apply local_lattice hS (axialUnit hν) (a k) hm
  intro y hy
  exact dite_eq_right (fun h => hk.2 i y h hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
