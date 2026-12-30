module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Quadrature
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A table in axial units against a word of spins in the probe normalization.
The sites of each spin may vary with the mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical NonGaussian Filter MeasureTheory Set QFTInfra.Foundation
open Planar.Stress (position)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (Tracks Clean monic value)
open scoped Topology

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {a : ℕ → Spacing} {Q : FieldLaw 2}
    {π : ℕ → Point 2 → Site} {d : ℕ → Fin n → Site} {V : Set (Point 2)} {Z : Table} {x : Config 2 n}

private theorem monic_read (z : ℝ) (π : Point 2 → Site) (l : Fin n → Fin 2) (σ : SpinConfiguration 2) :
    Table.sample z π (monic l x) σ = z ^ n * ∏ j, (σ (π (x j))).val (l j) := by
  simp only [Table.sample, monic, map_prod, MvPolynomial.eval_X,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem weighted_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (l : Fin n → Fin 2) (hx : Function.Injective x) (hv : ∀ j, x j ∉ V)
    (hd : ∀ j, Tendsto (fun i => position (a i) (d i j)) atTop (𝓝 (x j)))
    (hZ : Z ∈ Clean V) (hπ : Tracks a π V) :
    Tendsto (fun i => weightedMoment ν (probeUnit ν S p (a i)).val l (d i)
      (Table.sample (axialUnit hν (a i)).val (π i) Z)) atTop
      (𝓝 (Real.sqrt (line Q 1) ^ n * value (normalizedKernel Q) (monic l x * Z))) := by
  let χ (i : ℕ) : Point 2 → Site := Function.extend x (d i) (π i)
  have hx' (i j) : χ i (x j) = d i j := hx.extend_apply _ _ _
  have he (i) : EqOn (χ i) (π i) V := by
    intro y hy
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact hv j hy
  have hχ : Tracks a χ (range x ∪ V) := by
    rintro y (⟨j, rfl⟩ | hy)
    · simp only [hx']
      exact hd j
    · exact (hπ y hy).congr fun i => congrArg (position _) (he i hy).symm
  have hdis : Disjoint (range x) V := Set.disjoint_left.mpr (by
    rintro _ ⟨j, rfl⟩
    exact hv j)
  have ht := Table.sample_limit hν hS hp ha hl
    (Table.clean_mul (Table.clean_monic l hx (fun i => mem_range_self i)) hZ hdis) hχ
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp (show Q ∈ clusterLaws ν S p from ⟨a,ha,hl⟩)
  have hr := (axialUnit_ratio hν hS hp ha hl hu).inv₀ (inv_ne_zero (Real.sqrt_pos.mpr hu).ne')
  rw [inv_inv] at hr
  refine ((hr.pow n).mul ht).congr fun i => ?_
  rw [Table.sample_mul, Table.sample_congr hZ (he i), weightedMoment]
  simp only [Pi.mul_apply, monic_read, hx', mul_assoc, integral_const_mul]
  rw [inv_div, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (axialUnit hν (a i)).property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
