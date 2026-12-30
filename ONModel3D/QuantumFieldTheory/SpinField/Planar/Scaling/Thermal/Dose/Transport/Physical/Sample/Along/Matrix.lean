module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Analytic horizontal motion of two plane vectors with a macroscopic
vertical gap. The vectors may change arbitrarily with the lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (Whole forward forward_norm)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {ι : Type*} {U : Ultrafilter ι} {h : ι → ℝ} {d b : ℝ} {m : ι → ℕ}

private theorem space {p : ℕ} (hd : 0 < d) (ha : Tendsto h (U : Filter ι) (𝓝 0))
    (hp : ∀ᶠ i in (U : Filter ι), 0 < h i)
    (hm : ∀ᶠ i in (U : Filter ι), d ≤ h i * (m i:ℝ)) :
    ∀ᶠ i in (U : Filter ι), p ≤ m i := by
  have hl := ha.mul_const (p:ℝ)
  rw [zero_mul] at hl
  filter_upwards [hp,hm,hl.eventually (gt_mem_nhds hd)] with i hi hg hj
  exact Nat.cast_le.mp ((mul_le_mul_iff_right₀ hi).mp (hj.le.trans hg))

theorem matrix_line (j : Fin 2) (hd : 0 < d) (hb : 0 ≤ b)
    (ha : Tendsto h (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < h i)
    (hm : ∀ᶠ i in (U : Filter ι), d ≤ h i * (m i:ℝ))
    {x y : ι → Whole ν} (hx : ∀ᶠ i in (U : Filter ι), ‖x i‖ * ‖y i‖ ≤ b) :
    ∃ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) ∧
      (∀ n t, |iteratedDeriv n g t| ≤ b*(1000000/d)^n*n.factorial) ∧
      ∀ (r : ι → ℤ) t, Tendsto (fun i => h i * r i) (U : Filter ι) (𝓝 t) →
        Tendsto (fun i => (⟪x i,move hν j (r i)
          ((forward hν ^ m i) (y i))⟫_ℂ).re) (U : Filter ι) (𝓝 (g t)) := by
  let f (n : ℕ) (i : ι) := read hν j (h i) (m i) (x i) (y i) n
  have hf : Difference U h f (fun n => b*(1000000/d)^n*n.factorial) := by
    refine ⟨hp,ha,?_,?_⟩
    · intro n
      filter_upwards [hp] with i hi
      exact read_step hν j hi _ _ _ n
    intro n
    filter_upwards [hp,hm,hx,space (p := 16*n) hd ha hp hm] with i hi hg hy hl
    exact read_bound hν j hi hd hg hl hy
  obtain ⟨g,hg,hg',hl⟩ := hf.analytic hb (by positivity)
  refine ⟨g,hg,hg',fun r t ht => ?_⟩
  simpa only [f,read_zero] using hl r t ht

/-- The plane representation only has to hold on a member of the filter.
A single pair of vectors accounts for every horizontal displacement. -/
theorem representation_line (j : Fin 2) (hd : 0 < d) (hb : 0 ≤ b)
    (ha : Tendsto h (U : Filter ι) (𝓝 0)) (hp : ∀ᶠ i in (U : Filter ι), 0 < h i)
    (hm : ∀ᶠ i in (U : Filter ι), d ≤ h i * (m i:ℝ))
    {q : ι → ℤ → ℝ} (hrep : ∀ᶠ i in (U : Filter ι), ∃ x y : Whole ν,
      ‖x‖ * ‖y‖ ≤ b ∧ ∀ k, q i k =
        (⟪x,move hν j k ((forward hν ^ m i) y)⟫_ℂ).re) :
    ∃ g : ℝ → ℝ, (∀ t, AnalyticAt ℝ g t) ∧
      (∀ n t, |iteratedDeriv n g t| ≤ b*(1000000/d)^n*n.factorial) ∧
      ∀ (r : ι → ℤ) t, Tendsto (fun i => h i * r i) (U : Filter ι) (𝓝 t) →
        Tendsto (fun i => q i (r i)) (U : Filter ι) (𝓝 (g t)) := by
  let A (i : ι) (x y : Whole ν) := ‖x‖ * ‖y‖ ≤ b ∧
    ∀ k, q i k = (⟪x,move hν j k ((forward hν ^ m i) y)⟫_ℂ).re
  have hs (i : ι) : ∃ x y, (∃ u v, A i u v) → A i x y := by
    by_cases hh : ∃ u v, A i u v
    · obtain ⟨u,v,hu⟩ := hh
      exact ⟨u,v,fun _ => hu⟩
    exact ⟨0,0,fun h => False.elim (hh h)⟩
  choose x y hxy using hs
  obtain ⟨g,hg,hg',hl⟩ := matrix_line hν j hd hb ha hp hm
    (x := x) (y := y) (hrep.mono fun i hi => (hxy i hi).1)
  refine ⟨g,hg,hg',fun r t ht => (hl r t ht).congr' ?_⟩
  exact hrep.mono fun i hi => ((hxy i hi).2 (r i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
