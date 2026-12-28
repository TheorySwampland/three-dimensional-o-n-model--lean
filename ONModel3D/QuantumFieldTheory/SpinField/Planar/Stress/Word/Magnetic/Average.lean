module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-!
# Independent real-component windows on the lattice

Expand each sampled window over its own finite set of sites. The exact
grid masses remain in the bound until the spacing tends to zero.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Scaling.Collision Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt latticePoint)
open Collision.Split.Translation (Sample sample_exists)
open Collision.Spot.Average (Picks score sites score_sum score_nonneg)
open scoped Topology

namespace Magnetic

variable {ν : State} {S : LatticeFamily} {n : ℕ}

private theorem component_sample (hS : IsRawField S) (z : UnitFn) {a : Spacing}
    {f : RealTest} {s : Finset Site} (hs : Sample a f s) (i : Fin 2) (σ : SpinConfiguration 2) :
    ((z a).val • S a σ) (componentTest i f) =
      ∑ x : ↥s, Split.Translation.weight a f (fun _ : Fin 1 => x) *
        ((z a).val * (σ x.val).val i) := by
  let P (x : Site) := (a.val ^ 3 * f (latticePoint a.val x)) * ((z a).val * (σ x).val i)
  have hp : HasSum P (((z a).val • S a σ) (componentTest i f)) := by
    apply ((lattice_scaled hS z a).2 σ (componentTest i f)).congr_fun
    intro x
    symm
    erw [inner_componentTest (N := 2)]
    change a.val ^ 3 * (z a).val * (f (latticePoint a.val x) * (σ x).val i) = P x
    exact mul_mul_mul_comm _ _ _ _
  have he := hp.unique (hasSum_sum_of_ne_finset_zero (s := s) fun i hi => by
    simp only [P, hs i hi, mul_zero, zero_mul])
  rw [he, ← Finset.sum_coe_sort]
  simp only [P, Split.Translation.weight, Fin.prod_univ_one]

private theorem product_sample (hS : IsRawField S) (z : UnitFn) {a : Spacing}
    (l : Fin n → Fin 2) {f : Fin n → RealTest} {s : Fin n → Finset Site}
    (hs : ∀ i, Sample a (f i) (s i)) (σ : SpinConfiguration 2) :
    (∏ i, ((z a).val • S a σ) (componentTest (l i) (f i))) =
      ∑ u : Picks s, score a f u *
        ((z a).val ^ n * ∏ i, (σ (sites u i)).val (l i)) := by
  simp_rw [fun i => component_sample hS z (hs i) (l i) σ]
  rw [Fintype.prod_sum]
  simp only [score, sites, Finset.prod_mul_distrib, Fin.prod_const]

theorem moment_sample (ν : State) (hS : IsRawField S) (z : UnitFn) {a : Spacing}
    (l : Fin n → Fin 2) {f : Fin n → RealTest} {s : Fin n → Finset Site}
    (hs : ∀ i, Sample a (f i) (s i)) :
    mixedMoment (law ν S z a) (fun i => componentTest (l i) (f i)) =
      ∑ u : Picks s, score a f u * ((z a).val ^ n * spinMoment ν l (sites u)) := by
  rw [law, (lattice_scaled hS z).mixedMoment_map]
  simp_rw [product_sample hS z l hs]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, spinMoment]
  · intro u _
    exact (((continuous_spinProduct (N := 2) l (sites u)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _).const_mul _

/-- A uniform bound for the point readings gives a relative error against
the window product, with the same error constant. -/
theorem average (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (l : Fin n → Fin 2) {f : Fin n → RealTest} {y : Config 2 n} {δ : ℝ}
    (hf : ∀ i, IsUnitBumpAt (f i) (y i) δ) {c ε : ℝ}
    (h : ∀ u : Fin n → Site, (∀ i, dist (position a (u i)) (y i) ≤ δ) →
      |(z a).val ^ n * spinMoment ν l u - c| ≤ ε) :
    |mixedMoment (law ν S z a) (fun i => componentTest (l i) (f i)) -
      c * (∏ i, gridMass a (f i))| ≤ ε * (∏ i, gridMass a (f i)) := by
  choose s hs hu using fun i => sample_exists a (hf i)
  rw [moment_sample ν hS z l hs, ← score_sum hs, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have hp : 0 ≤ score a f u := score_nonneg hf u
  rw [mul_comm (score a f u), ← sub_mul, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right (h (sites u) (fun i => hu i (u i))) hp

theorem mass_limit {a : ℕ → Spacing} (ha : Vanishing a)
    {f : Fin n → RealTest} {y : Config 2 n} {δ : ℝ}
    (hf : ∀ i, IsUnitBumpAt (f i) (y i) δ) :
    Tendsto (fun k => ∏ i, gridMass (a k) (f i)) atTop (𝓝 (1 : ℝ)) := by
  have hm (i : Fin n) : Tendsto (fun k => gridMass (a k) (f i)) atTop (𝓝 1) := by
    simpa only [(hf i).mass] using tendsto_gridMass ha (f i)
  simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun i _ => hm i)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
