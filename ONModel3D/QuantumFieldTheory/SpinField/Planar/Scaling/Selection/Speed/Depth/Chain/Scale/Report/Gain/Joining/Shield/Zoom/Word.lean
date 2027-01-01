module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Blocks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the true shared magnetic sample for the entire separated point
word. The wall estimate pays once per point, independently of every exterior test. -/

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

def legWord (hν : IsFreeBoundaryState betaChi ν) (a : ℕ → Spacing)
    (Δ : ℝ) (r : Fin n → Spacing) (o : ℕ → Fin n → Site) (d : Fin n → Fin 2)
    (k : ℕ) : Observable := fun σ =>
  ∏ i, ((r i).val^Δ * (axialUnit hν (a k)).val) * (σ (o k i)).val (d i)

theorem legWord_bounded (hν : IsFreeBoundaryState betaChi ν) (a : ℕ → Spacing)
    (Δ : ℝ) (r : Fin n → Spacing) (o : ℕ → Fin n → Site) (d : Fin n → Fin 2)
    (k : ℕ) : IsBoundedObservable (legWord hν a Δ r o d k) :=
  IsBoundedObservable.of_continuous (continuous_finsetProd _ fun i _ =>
    continuous_const.mul ((EuclideanSpace.proj (d i)).continuous.comp (continuous_apply (o k i)).subtypeVal))

theorem guard_at (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (d : Fin n → Fin 2)
    {K : ℝ} (hb : ∀ i σ, |(r i).val^Δ * (axialUnit hν (a k)).val *
      face (cellRadius (r i) (a k)) (o k i) (d i) σ| ≤ K)
    (hd : Pairwise fun i j => Disjoint (move (o k i) (box (cellRadius (r i) (a k))))
        (move (o k j) (box (cellRadius (r j) (a k)))))
    {Z : Observable} (hZ : IsBoundedObservable Z)
    (he : ∀ i σ η, Z (fillRegion (hole (cellRadius (r i) (a k)) (o k i)) σ η) = Z σ) :
    |∫ σ, legWord hν a Δ r o d k σ * Z σ ∂ν.toMeasure| ≤
      K^n * ∫ σ, |Z σ| ∂ν.toMeasure := by
  let u := fun i => (r i).val^Δ * (axialUnit hν (a k)).val
  let f := fun i => face (cellRadius (r i) (a k)) (o k i) (d i)
  let X : Observable := fun σ => ∏ i, u i * f i σ
  have hx : IsBoundedObservable X := IsBoundedObservable.of_continuous
    (continuous_finsetProd _ fun i _ => continuous_const.mul (face_continuous ..))
  have hh : (∫ σ, legWord hν a Δ r o d k σ * Z σ ∂ν.toMeasure) =
      ∫ σ, X σ * Z σ ∂ν.toMeasure := by
    have hw := word_update hν (fun i => show 0 < cellRadius (r i) (a k) from
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hd d Finset.univ hZ (fun i _ => he i)
    change (∫ σ, (∏ i, u i * (σ (o k i)).val (d i)) * Z σ ∂ν.toMeasure) = _
    simp only [X,Finset.prod_mul_distrib,mul_assoc,integral_const_mul]
    exact congrArg (fun z => (∏ i, u i) * z) hw.symm
  rw [hh,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hx.mul hZ).integrable ν).abs
    ((hZ.integrable ν).abs.const_mul _) fun σ => ?_)
  change |X σ * Z σ| ≤ _
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  unfold X
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => abs_nonneg _) (fun i _ => hb i σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
