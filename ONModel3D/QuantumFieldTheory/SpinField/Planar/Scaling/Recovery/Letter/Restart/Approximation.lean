module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Moment
import Mathlib.Tactic.Linarith

/-! Simultaneous mean-square approximation of continuous spin
observables by bounded magnetic readouts on a common lattice.
The result is stable under finite linear combinations. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory Filter Critical Scaling Layer.Match
open scoped Topology
local notation "Ω" => SpinConfiguration 2

structure Approx (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (l : Filter ℕ)
    (D : ℕ → ℕ) (F : ℕ → Ω → ℝ) (X : Field 2 → ℝ) : Prop where
  continuous : Continuous X
  bounded : ∃ B : ℝ, ∀ ω, |X ω| ≤ B
  source : ∀ k, Continuous (F k)
  realized : ∀ k, Continuous fun σ => X (Sphere.sample ν S (D k) σ)
  error : Tendsto (fun k => ∫ σ, (F k σ - X (Sphere.sample ν S (D k) σ))^2 ∂ν.toMeasure)
    l (𝓝 0)

namespace Approx

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {F G : ℕ → Ω → ℝ} {X Y : Field 2 → ℝ}

theorem zero : Approx ν S l D (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨continuous_const,⟨0,fun _ => abs_zero.le⟩,fun _ => continuous_const,
    fun _ => continuous_const,?_⟩
  simp only [sub_self,sq,zero_mul,integral_zero,tendsto_const_nhds]

theorem integrable_error (h : Approx ν S l D F X) (k : ℕ) :
    Integrable (fun σ => (F k σ - X (Sphere.sample ν S (D k) σ))^2) ν.toMeasure :=
  (((h.source k).sub (h.realized k)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem add (h : Approx ν S l D F X) (g : Approx ν S l D G Y) :
    Approx ν S l D (fun k σ => F k σ + G k σ) (fun ω => X ω + Y ω) := by
  obtain ⟨B,hB⟩ := h.bounded
  obtain ⟨C,hC⟩ := g.bounded
  refine ⟨h.continuous.add g.continuous,⟨B+C,fun ω =>
    (abs_add_le _ _).trans (add_le_add (hB ω) (hC ω))⟩,
    fun k => (h.source k).add (g.source k),fun k => (h.realized k).add (g.realized k),?_⟩
  have ht := (h.error.add g.error).const_mul 2
  rw [add_zero,mul_zero] at ht
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) ht
  rw [← integral_add (h.integrable_error k) (g.integrable_error k),← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((h.integrable_error k).add (g.integrable_error k)).const_mul _)
  refine .of_forall fun σ => ?_
  have he (x y z w : ℝ) : (x + y - (z + w))^2 ≤ 2 * ((x-z)^2 + (y-w)^2) := by
    nlinarith only [sq_nonneg ((x-z)-(y-w))]
  exact he _ _ _ _

theorem mul (h : Approx ν S l D F X) (a : ℝ) :
    Approx ν S l D (fun k σ => a * F k σ) (fun ω => a * X ω) := by
  obtain ⟨B,hB⟩ := h.bounded
  refine ⟨continuous_const.mul h.continuous,⟨|a| * B,fun ω =>
    (abs_mul a (X ω)).le.trans (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _))⟩,
    fun k => continuous_const.mul (h.source k),fun k => continuous_const.mul (h.realized k),?_⟩
  have ht := h.error.const_mul (a^2)
  rw [mul_zero] at ht
  refine ht.congr fun k => ?_
  simp only [← mul_sub,mul_pow,integral_const_mul]

theorem sum {I : Type*} (V : Finset I) {f : I → ℕ → Ω → ℝ} {x : I → Field 2 → ℝ}
    (h : ∀ i ∈ V, Approx ν S l D (f i) (x i)) :
    Approx ν S l D (fun k σ => ∑ i ∈ V, f i k σ) (fun ω => ∑ i ∈ V, x i ω) := by
  classical
  induction V using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (ν := ν) (S := S) (l := l) (D := D))
  | @insert i V hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

end Approx
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
