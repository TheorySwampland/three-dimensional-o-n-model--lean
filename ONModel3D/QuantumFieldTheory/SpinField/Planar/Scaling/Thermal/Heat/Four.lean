module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Moving

/-! Expand the two dot products in their actual real spin coordinates.
The connected subtraction uses the same-temperature means of the two
dipoles, both expressed in the original field unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

def colors (i j : Fin 2) : Fin 4 → Fin 2 := ![i,i,j,j]

def sites (p q : Pair) : Fin 4 → Site := ![p.1,p.2,q.1,q.2]

def moment (ν : State) (p q : Pair) : ℝ :=
  ∫ σ, realPair p σ * realPair q σ ∂ν.toMeasure

theorem covariance_sub (ν : State) (p q : Pair) :
    covariance ν p q = moment ν p q - readCharge ν (word p) * readCharge ν (word q) := by
  have hi : Integrable (fun σ => realPair p σ * realPair q σ) ν.toMeasure :=
    ((continuous_realPair p).mul (continuous_realPair q)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj : Integrable (realPair q) ν.toMeasure :=
    (continuous_realPair q).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [covariance, product, centered, sub_mul]
  rw [integral_sub hi (hj.const_mul _), integral_const_mul, moment]
  simp only [realPair_eq]
  rfl

theorem dot (p : Pair) (σ : SpinConfiguration 2) :
    realPair p σ = ∑ i : Fin 2, (σ p.1).val i * (σ p.2).val i := by
  have he : realPair p σ = inner ℝ (σ p.1).val (σ p.2).val := by
    rw [realPair_eq, XY.inner_eq]
    rfl
  rw [he, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (∑ i : Fin 2, (σ p.1).val i * star ((σ p.2).val i)) = _
  simp

theorem moment_eq (ν : State) (p q : Pair) :
    moment ν p q = ∑ i : Fin 2, ∑ j : Fin 2, spinMoment ν (colors i j) (sites p q) := by
  let W (i j : Fin 2) (σ : SpinConfiguration 2) :=
    ∏ k, (σ (sites p q k)).val (colors i j k)
  have hi (i j) : Integrable (W i j) ν.toMeasure :=
    (continuous_spinProduct (N := 2) (colors i j) (sites p q)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      realPair p σ * realPair q σ = ∑ i : Fin 2, ∑ j : Fin 2, W i j σ := by
    rw [dot, dot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [W, colors, sites, Fin.prod_univ_succ, mul_assoc]
  simp only [moment, he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

def table (r s : Spacing) (u : Shape) : Config 2 4 :=
  ![r.val • u.1.1, r.val • u.1.2, s.val • u.2.1, s.val • u.2.2]

def row (a r s : Spacing) (u : Shape) : Fin 4 → Site :=
  sites (index (mesh a r) u.1) (index (mesh a s) u.2)

theorem value_eq (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape) :
    value ν z a r s u =
      (∑ i : Fin 2, ∑ j : Fin 2, (z a).val ^ 4 * spinMoment ν (colors i j) (row a r s u)) -
        external ν z a r u.1 * external ν z a s u.2 := by
  rw [value, covariance_sub, moment_eq, mul_sub]
  simp only [Finset.mul_sum, row, external]
  ring

theorem row_limit {a : ℕ → Spacing} (ha : Vanishing a) (r s : Spacing)
    {u : Shape} {v : ℕ → Shape} (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => Stress.position (a k) ∘ row (a k) r s (v k)) atTop (𝓝 (table r s u)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact tendsto_position ha r hv.fst_nhds.fst_nhds
  · exact tendsto_position ha r hv.fst_nhds.snd_nhds
  · exact tendsto_position ha s hv.snd_nhds.fst_nhds
  · exact tendsto_position ha s hv.snd_nhds.snd_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
