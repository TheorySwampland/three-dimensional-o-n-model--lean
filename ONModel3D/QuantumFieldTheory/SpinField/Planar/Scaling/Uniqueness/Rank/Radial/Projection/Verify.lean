module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Open

/-!
# A finite lattice test for the moving symmetric cubic unit ball

The list of rows, its finite set of lattice probes and the acceptance
threshold are fixed throughout a neighborhood. Each nearby law is
tested along every sequence that realizes that law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (hb : Bond.Recovers ν hS p) (ht : Current.BoundedTwist)
    (x : ↥(clusterLaws ν S p))

open Critical.Interaction

include hν hS hp in
theorem size_limit (s : Finset Row) (u : ↥s) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val)) :
    Tendsto (fun j => size (observation s (fun w => grid ν S p (a j) w)) u)
      atTop (𝓝 ‖combine (template d x) u.val‖) := by
  have hc : Continuous (fun A : Fin 3 → ↥s → ↥s → ℝ => size A u) := by
    unfold size
    fun_prop
  have h := hc.continuousAt.tendsto.comp (observation_limit hν hS hp d x s ha hl)
  simpa only [Function.comp_def,size,Fin.val_zero,pow_zero,one_apply_eq_self,
    real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using h

def Tested : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∃ s : Finset Row, ∀ᶠ y in 𝓝 x, ∀ a : ℕ → Spacing, Vanishing a →
    Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 y.val) →
    ∀ᶠ j in atTop, Tests (symmetric hν hS hp d y ⊓ level (step d y) 3)
      (fun u : ↥s => combine (template d y) u.val)
      (observation s (fun w => grid ν S p (a j) w)) δ ε

include hb ht in
theorem tested (g : Regular (step d) (symmetric hν hS hp d) 3 x) : Tested hν hS hp d x := by
  intro ε hε
  let B := cost g.r 3 g.M
  have hB : 0 < B := cost_pos g.below g.upper
  let δ := ε / (10*(1+B))
  have hd : 0 < δ := by unfold δ; positivity
  have he : 10*(1+B)*δ ≤ ε := (mul_div_cancel₀ ε (by positivity : 10*(1+B) ≠ 0)).le
  have f := family hν hS hp d hb ht
  obtain ⟨s,hs⟩ := f.cover_level (by norm_num) g.upper g.high_slice δ hd
  refine ⟨δ,hd,s,?_⟩
  filter_upwards [hs,g.control f] with y hy hy'
  intro a ha hl
  have hh (u : ↥s) := ((Metric.tendsto_nhds.mp
    (deviation_limit hν hS hp d y hb ht s u ha hl) δ hd).and
    (Metric.tendsto_nhds.mp (size_limit hν hS hp d y s u ha hl) δ hd))
  filter_upwards [eventually_all.mpr hh] with j hj
  simp only [Real.dist_eq] at hj
  refine certify hB hd he ?_ (fun i => hy' _ (combine_mem (f.mem y) i.val)) hj
  intro v hv hn
  obtain ⟨c,hc,_,hu,hr⟩ := hy v hv hn
  exact ⟨⟨c,hc⟩,hu,hr⟩

include hb ht in
theorem dense_tested : Dense (interior {x | Tested hν hS hp d x}) := by
  refine (regular_both hν hS hp d hb ht).mono fun x hx => ?_
  obtain ⟨g⟩ := hx
  exact mem_interior_iff_mem_nhds.mpr (g.nearby.mono
    fun y hy => hy.elim (tested hν hS hp d hb ht y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
