module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Advance
import Mathlib.Tactic.Linarith

/-! Support of a turned sample in the slab, including the one-layer
gap required for the orientation after the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening

open Filter MeasureTheory StatisticalMechanics NonGaussian Critical Metric
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Equator.Loop.Time.Light.Plane (count)
open Axis.Purity.Insert (Grid Location box_band wall_below wall_large)
open Axis.Purity.Insert.Rotation (turned)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin
open Stiffness.Markov (reindex reindex_symm lower upper)
open Thermal.Exclusion.Detection.Mixing.Purify (recenter)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (recenter_time atTime)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {a b ρ : ℝ} {q : ℕ → ℕ} {y : Location} {Z : Table}

open MvPolynomial in
theorem continuous_sample (z : ℝ) (π : Location → Site) (T : Table) :
    Continuous (sample z π T) := by
  induction T using MvPolynomial.induction_on with
  | C a =>
    have h : sample z π (C a) = fun _ => a := funext fun _ => eval_C a
    rw [h]
    exact continuous_const
  | add S T hS hT =>
    rw [sample_add]
    exact hS.add hT
  | mul_X T v hT =>
    rw [sample_mul]
    refine hT.mul ?_
    have h : sample z π (X v) = fun σ => z * (σ (π v.2)).val v.1 := funext fun _ => eval_X v
    rw [h]
    exact continuous_const.mul ((EuclideanSpace.proj v.1).continuous.comp
      (continuous_apply (π v.2)).subtypeVal)

def sampleWall (y : Location) (Z : Table) (i : ℕ) : Thermal.Exclusion.Wall.Observable :=
  ⟨sampleAt g y Z i,continuous_sample _ _ _⟩

theorem band (hq : At g q (y 2)) (hρ : 0 < ρ) (hZ : Z ∈ Clean (ball 0 ρ))
    (ha : 16*ρ < a) (hb : 16*ρ < b) :
    ∀ᶠ i in U, ∃ r : ℕ, DependsOn (rotatedAt g q y Z i) {u : Site | |u 0| ≤ (r:ℤ)} ∧
      r < span t a i ∧ r < span t b i := by
  filter_upwards [g.inside (follows hq) hρ.le (turned_ball hρ hZ),wall_large g.tends hρ 1,
    wall_below g.tends hρ.le ha,wall_below g.tends hρ.le hb] with i hi hs h₁ h₂
  refine ⟨⌊ρ * Real.exp (t i)⌋₊,?_,by unfold span; omega,by unfold span; omega⟩
  rw [rotatedAt,sampleAt,alignment]
  intro σ τ he
  apply hi
  intro u hu
  apply he (placeAt t y i + u)
  change |(placeAt t y i + u) 0| ≤ _
  rw [Pi.add_apply,show placeAt t y i 0 = 0 from rfl,zero_add]
  exact box_band hu

variable {p d r : ℕ} {Z' : Planar.Stress.Fixed.Observable}

theorem original (h : DependsOn (Z' ∘ reindex (Outside.turn p)) {u : Site | |u 0| ≤ (r:ℤ)}) :
    DependsOn Z' {u : Site | |(p:ℤ)-u 2| ≤ (r:ℤ)} := by
  intro σ τ he
  have hs := @h (reindex (Outside.turn p).symm σ) (reindex (Outside.turn p).symm τ)
  simp only [Function.comp_apply,show ∀ ω : SpinConfiguration 2,
    reindex (Outside.turn p) (reindex (Outside.turn p).symm ω) = ω from
      fun ω => by
        funext x
        exact congrArg ω ((Outside.turn p).symm_apply_apply x)] at hs
  refine hs fun x hx => he ((Outside.turn p).symm x) ?_
  change |(p:ℤ)-((p:ℤ)-x 0)| ≤ (r:ℤ)
  rw [sub_sub_cancel]
  exact hx

theorem past_band (h : DependsOn (Z' ∘ reindex (Outside.turn p)) {u : Site | |u 0| ≤ (r:ℤ)})
    (hd : p+r ≤ d) : DependsOn Z' (lower 2 (d:ℤ)) := by
  apply (original h).mono
  intro x hx
  have hh := abs_le.mp (show |(p:ℤ)-x 2| ≤ (r:ℤ) from hx)
  change x 2 ≤ (d:ℤ)
  omega

theorem future_band {Z : Thermal.Exclusion.Wall.Observable}
    (h : DependsOn (⇑Z ∘ reindex (Outside.turn p)) {u : Site | |u 0| ≤ (r:ℤ)})
    (hd : d+r < p) : DependsOn (recenter d Z) (upper 2 1) := by
  rw [recenter_time]
  intro σ τ he
  apply original h
  intro x hx
  refine he (Pi.single 2 (-(d:ℤ)) + x) ?_
  have hh := abs_le.mp (show |(p:ℤ)-x 2| ≤ (r:ℤ) from hx)
  change 1 ≤ (Pi.single 2 (-(d:ℤ)) + x : Site) 2
  rw [Pi.add_apply,Pi.single_eq_same]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Opening
end
