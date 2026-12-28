module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Comparison
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Price.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-! A local one-sided comparison of neutral charges suffices for
inversion of every separated real word. The measured axial unit fixes
order two, and the other words use only finitely many sign tests at
their own order. The patch is then enlarged by analyticity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open FirstZero.Ball (Away pull)
open Heat.Sign (coefficient)
open Length (Band)
open Stress (position)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {n : ℕ} {Δ : ℝ} {V : Set (Point 2)} {X : Config 2 n}

namespace Reconstruction

private def reading (b : ℕ → Band) (a z : ℕ → Spacing) (l : Fin n → Fin 2)
    (X : Config 2 n) (j : ℕ) :=
  (Real.sqrt 2 * (z j).val)^n * spinMoment (XY.freeState (b j)) l (Collision.cell (a j) ∘ X)

private theorem read_eq (b : ℕ → Band) (a z : ℕ → Spacing) (l : Fin n → Fin 2)
    (X : Config 2 n) (j : ℕ) :
    2^n * reading b a z l X j = ∑ s : Fin n → Bool,
      ((Real.sqrt 2)^n * coefficient s l) * signed b a z s X j := by
  unfold reading
  rw [mul_left_comm, expansion (Length.Return.Active.band (b j)) l _, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [signed,mul_pow]; ring

private theorem read_limit (h : Realization S b a z P) (hS : IsRawField S)
    (l : Fin n → Fin 2) (hi : Function.Injective X) :
    Tendsto (reading b a z l X) atTop (𝓝 (componentKernel P n l X)) := by
  refine h.moving_component (x := fun j => Collision.cell (a j) ∘ X) hS l hi ?_
  exact tendsto_pi_nhds.mpr fun i =>
    (tendsto_rounded (X i)).comp (Ratio.tendsto_atBot_of_vanishing h.fine)

theorem Comparison.equal (hc : Comparison b a z Δ V)
    (h : Realization S b a z P) (hS : IsRawField S)
    (hz : 0 ∉ V) (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V)
    (hn : n ≠ 0) (hp : n ≠ 2) (l : Fin n → Fin 2)
    (hi : Function.Injective X) (hx : ∀ i, X i ∈ V) :
    componentKernel P n l X = pull Δ (componentKernel P n l) X := by
  let d := FirstZero.Ball.weight (-Δ) X
  have ht := ((read_limit h hS l hi).sub
    ((read_limit h hS l (inverted hi)).const_mul d)).const_mul ((2:ℝ)^n)
  have hl : Tendsto (fun j => ∑ s : Fin n → Bool,
      ((Real.sqrt 2)^n * coefficient s l) * difference b a z Δ s X j) atTop (𝓝 0) := by
    simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun s _ => (hc.both hz hv hn hp hi hx s).const_mul ((Real.sqrt 2)^n * coefficient s l))
  have he : (fun j => (2:ℝ)^n * (reading b a z l X j -
      d * reading b a z l (positions X) j)) =ᶠ[atTop] (fun j => ∑ s : Fin n → Bool,
        ((Real.sqrt 2)^n * coefficient s l) * difference b a z Δ s X j) := by
    filter_upwards with j
    rw [mul_sub, mul_left_comm ((2:ℝ)^n) d,read_eq,read_eq,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [difference]; unfold d; ring
  have hzero := tendsto_nhds_unique_of_eventuallyEq ht hl he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))

theorem pair_pull {K : Kernel 2} (hu : UnitTwoPoint K Δ)
    (l : Fin 2 → Fin 2) {x : Config 2 2} (hi : Function.Injective x) (ha : Away x) :
    K 2 l x = pull Δ (K 2 l) x := by
  have he (y : Config 2 2) (hy : Function.Injective y) :
      K 2 l y = if l 0 = l 1 then powerKernel Δ (y 0) (y 1) else 0 := by
    have hxy := hy.ne (show (0:Fin 2) ≠ 1 by decide)
    have hh := hu (l 0) (l 1) _ _ hxy
    erw [show ![l 0,l 1] = l by funext i; fin_cases i <;> rfl,
      show ![y 0,y 1] = y by funext i; fin_cases i <;> rfl] at hh
    exact hh
  rw [pull,he x hi,he (positions x) (inverted hi),FirstZero.Ball.power_positions Δ ha]
  split
  · rw [← mul_assoc, FirstZero.Ball.weight_cancel Δ ha, one_mul]
  · rw [mul_zero]

end Reconstruction

theorem Realization.conformal_of_charges (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (ho : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    (hv : Set.MapsTo UniqueCFT.Kelvin.inv V V)
    (he : Reconstruction.Comparison b a z Δ V) :
    Conformal (componentKernel P) Δ := by
  obtain ⟨_,_,_,_,ha,hd,hu⟩ := h.canonical hS hs
  refine FirstZero.Ball.continue_pull ha ho hne hz ?_ hd
  intro n l X hi hx
  by_cases hn : n = 0
  · subst n
    simp only [pull,FirstZero.Ball.weight,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact congrArg (componentKernel P 0 l) (Subsingleton.elim _ _)
  by_cases hp : n = 2
  · subst n
    exact Reconstruction.pair_pull hu l hi (fun i e => hz (e ▸ hx i))
  exact he.equal h hS hz hv hn hp l hi hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
