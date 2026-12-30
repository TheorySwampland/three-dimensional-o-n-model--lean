module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The divergence of the limit stress decays like the fourth inverse power of
the time, because its value is bounded on the compact set of all cluster
laws. It is a decaying closed one-form of orbits. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Pair.Physical (value)
open Radial (Plane Form)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves)
open Equator.Orbit (timeAct timeAct_mem)
open scoped Topology

theorem point_axis (s : ℝ) : point (s,0) = Pi.single 0 s := by
  funext i
  fin_cases i <;> simp [point]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ} {C γ c H b α κ : ℝ}

/-- The squared norm of one component of the flux as a value. -/
theorem flux_value (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b) (j : Fin 3) (v : ℝ) :
    value W Y k hk A (Equiv.swap 0 2 (Equiv.swap 1 2 j)) (timeAct p v Q) = Real.exp (8*v) *
      ‖flux r hν hS ha hl hn hu hV ht he W Y k hk A j (Real.exp v,0)‖^2 := by
  rw [value_dilation r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA hq hU hr,Equiv.swap_apply_self,
    flux,oneForm,point_axis]

theorem flux_decay (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hR : ∀ j, ContinuousOn (value W Y k hk A j) (clusterLaws ν S p)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j, ∀ s > (0:ℝ),
      ‖flux r hν hS ha hl hn hu hV ht he W Y k hk A j (s,0)‖ ≤ D / s^4 := by
  choose M hM hmax using fun j =>
    (clusterLaws_compact hν hS hp).exists_isMaxOn ⟨Q,hQ⟩ (hR j)
  let D := ∑ j, √|value W Y k hk A j (M j)|
  refine ⟨D,Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,fun j s hs => ?_⟩
  let l := Equiv.swap 0 2 (Equiv.swap 1 2 j)
  have h₁ := flux_value r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hA hq hU hr j (Real.log s)
  have h₂ : value W Y k hk A l (timeAct p (Real.log s) Q) ≤ value W Y k hk A l (M l) :=
    hmax l (timeAct_mem hν hS hp hQ _)
  have h₃ : Real.exp (8*Real.log s) = (s^4)^2 := by
    rw [mul_comm,← Real.rpow_def_of_pos hs,← pow_mul]
    exact_mod_cast Real.rpow_natCast s 8
  rw [Real.exp_log hs,h₃,← mul_pow] at h₁
  have h₄ : s^4 * ‖flux r hν hS ha hl hn hu hV ht he W Y k hk A j (s,0)‖ ≤ √|value W Y k hk A l (M l)| := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← h₁]
    exact h₂.trans (le_abs_self _)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h₄.trans (Finset.single_le_sum (f := fun j => √|value W Y k hk A j (M j)|)
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ l))

/-- The divergence of the limit stress as a decaying closed one-form. -/
theorem flux_form (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (hg : 4 ≤ (k:ℝ)) (hA : 1 < A) (hq : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H b)
    (hR : ∀ j, ContinuousOn (value W Y k hk A j) (clusterLaws ν S p)) (hM : Moves hν W Y k α κ A) :
    Form (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) (plane hν hV (ht.mono_left hu))
      (flux r hν hS ha hl hn hu hV ht he W Y k hk A) where
  orbit := flux_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ
  closed := flux_closed r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hq hA hM
  decay := by
    obtain ⟨D,hD,h⟩ := flux_decay r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg (zero_lt_one.trans hA).le hq hU hr hR
    refine ⟨D,fun j s hs => (h j s (zero_lt_one.trans_le hs)).trans ?_⟩
    exact div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_right₀ hs (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
