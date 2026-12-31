module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Phase

/-! Removing the strip yields a comparison for every annular
characteristic function, at fixed exterior distance. The resulting
difference no longer depends on the width of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)

variable (h : Realizes ν S p u M) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hj : Tendsto j l atTop) {Q : ι → Pair} {D : ι → Set Site}

open Thermal.Exclusion (sites mem_sites)
open Sample.Tilt (site cut spacing cut_le_site signal)
open Thermal.Dose.Uniform (phase)

variable {F G : ℕ → Annulus t} {g : Annulus t} {k : Face}

include hν hS hp hj

theorem Division.limit (d : Division g F G) (ht : 0 < t) (hr : Regions l (u ∘ j) Q t) :
    Tendsto (fun z : ℕ × ι =>
      Thermal.Dose.Uniform.phase h j Q g.val z.2 - Tilt.paired h j Q (F z.1) (G z.1) z.2)
      (atTop.curry l) (𝓝 0) := by
  have ht' := (d.total h hν hS hp hj ht hr).const_mul 2
  rw [mul_zero] at ht'
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun z => d.estimate h hS j Q z.1 z.2) ht')

theorem compare {R : ι → Pair} {r : Spacing} {Δ : ℝ}
    (hm : Tilt.Matches h l j Q R r Δ)
    (hq : Regions l (u ∘ j) Q 1) (hr : Regions l (u ∘ j) R r.val)
    (g : Annulus 1) :
    Tendsto (fun i => Thermal.Dose.Uniform.phase h j R (Annulus.outward r Δ g).val i -
      Thermal.Dose.Uniform.phase h j Q g.val i) l (𝓝 0) := by
  obtain ⟨d⟩ := divide g
  let f := Annulus.outward r Δ
  have h₁ := d.limit h hν hS hp hj one_pos hq
  have h₂ := (d.scaled r Δ).limit h hν hS hp hj r.property hr
  have h₃ : Tendsto (fun z : ℕ × ι => Tilt.paired h j R (f (right g z.1)) (f (left g z.1)) z.2 -
      Tilt.paired h j Q (right g z.1) (left g z.1) z.2) (atTop.curry l) (𝓝 0) := by
    intro s hs
    exact eventually_curry_iff.mpr (.of_forall fun n =>
      hm _ (by positivity) _ _ (gap g n) hs)
  have ht := (h₂.add h₃).sub h₁
  rw [zero_add,sub_zero] at ht
  have hz : Tendsto (fun z : ℕ × ι => Thermal.Dose.Uniform.phase h j R (f g).val z.2 -
      Thermal.Dose.Uniform.phase h j Q g.val z.2) (atTop.curry l) (𝓝 0) := by
    refine ht.congr fun z => ?_
    simp only [Function.comp_apply,f]
    abel
  intro s hs
  exact (eventually_curry_iff.mp (hz hs)).exists.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
