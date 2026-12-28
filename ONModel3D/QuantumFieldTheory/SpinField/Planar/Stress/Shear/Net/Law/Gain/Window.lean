module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Fourth
import Mathlib.Algebra.Order.Chebyshev

/-! The same posterior estimates used for the initial square norm
supply a fourth moment with polynomial dimension dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain
open Fixed.Construction.Mesh.Grid (dimension noiseMoment twelfth)

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {c B : ℝ}

theorem twelfth_square (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) :
    Integrable (fun ω => twelfth (fun u => S u ω) ^ 2) ν.toMeasure ∧
      (∫ ω, twelfth (fun u => S u ω)^2 ∂ν.toMeasure) ≤
        (Fintype.card (I × Fin 2) : ℝ)^2 * momentCost c B 24 := by
  have hu (u) : Integrable (fun ω => (S u ω)^24) ν.toMeasure ∧
      (∫ ω, (S u ω)^24 ∂ν.toMeasure) ≤ momentCost c B 24 := by
    simpa only [Even.pow_abs (show Even 24 by decide)] using (hS u).abs_moment hc hB 24
  let N := (Fintype.card (I × Fin 2) : ℝ)
  have hm := (twelfth_bound hc hB hS).1.aestronglyMeasurable
  have hi := (integrable_finsetSum Finset.univ (fun u _ => (hu u).1)).const_mul N
  have h (ω : Ω) : twelfth (fun u => S u ω)^2 ≤ N * ∑ u, S u ω ^ 24 := by
    have he := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u => S u ω^12)
    rw [Finset.card_univ] at he
    refine he.trans_eq (congrArg (N * ·) (Finset.sum_congr rfl fun u _ => ?_))
    exact (pow_mul (S u ω) 12 2).symm
  have hf : Integrable (fun ω => twelfth (fun u => S u ω)^2) ν.toMeasure :=
    hi.mono_nonneg (by simpa only [sq] using! hm.mul hm) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall h)
  refine ⟨hf,(integral_mono hf hi h).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun u _ => (hu u).1)]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun u _ => (hu u).2)) (by unfold N; positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold N
  ring

def windowCost (c B : ℝ) (N : ℝ) : ℝ :=
  (mixedCost c B ^ 2 * (5*N)^6)^2 * 3 * (1 + N^2 * momentCost c B 24 + (N*noiseMoment)^2)

private theorem three (x y : ℝ) : (1+x+y)^2 ≤ 3*(1+x^2+y^2) := by
  nlinarith only [sq_nonneg (1-x),sq_nonneg (1-y),sq_nonneg (x-y)]

theorem window (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    Fourth ν.toMeasure (fun ω => meanMixed ν S V n i b (fun u => S u ω))
      (windowCost c B (dimension I)) := by
  have hm := (measurable_meanMixed ν (fun k => (hS k).measurable)
    (fun j a l => (hV j a l).measurable) n i b).comp
      (Measurable.of_eval (fun u => (hS u).measurable))
  let N := (Fintype.card (I × Fin 2) : ℝ)
  let A := mixedCost c B ^ 2 * (5*dimension I)^6
  let Z := fun ω => twelfth (fun u => S u ω)
  let Y := fun ω => meanMixed ν S V n i b (fun u => S u ω)
  have hu (ω) : Y ω^4 ≤ A^2 * 3 * (1 + Z ω^2 + (N*noiseMoment)^2) := by
    rw [show 4 = 2*2 from rfl,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (meanMixed_sq hc hB hS hV n i b _) 2).trans ?_
    rw [mul_pow, mul_assoc (A^2)]
    exact mul_le_mul_of_nonneg_left (three _ _) (sq_nonneg _)
  obtain ⟨hi,hz⟩ := twelfth_square hc hB hS
  have hh := (((integrable_const 1).add hi).add
    (integrable_const ((N*noiseMoment)^2))).const_mul (A^2*3)
  have hy : Integrable (fun ω => Y ω^4) ν.toMeasure :=
    hh.mono_nonneg (hm.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hu)
  refine ⟨hm,hy,(integral_mono hy hh hu).trans ?_⟩
  rw [integral_const_mul,integral_add' ((integrable_const 1).add hi) (integrable_const _),
    integral_add' (integrable_const _) hi,integral_const,integral_const,probReal_univ,one_smul,one_smul]
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hd : N ≤ dimension I := le_add_of_nonneg_left zero_le_one
  have hs := momentCost_pos hc hB 24
  have hq := Grid.noiseMoment_nonneg
  unfold windowCost
  refine mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (hz.trans ?_)) ?_) (by positivity)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hd 2) hs.le
  · exact pow_le_pow_left₀ (mul_nonneg hn hq) (mul_le_mul_of_nonneg_right hd hq) 2

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
