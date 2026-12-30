module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Density.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
import Mathlib.Tactic.Positivity

/-! Expand a signed table using the same resolution for every monomial.
All retained factors stay in their original supports, and the error is
small in the full law and uniformly in the exterior free law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Fixed (Observable)
open Stress.Multiple.Expansion.Window (Block Table)
open Stress.Fixed.Gap.Report (Outside)
open Point.Trim (sample sample_continuous)
open Recovery.Strong.Mesh (field)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {K : Kernel 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R : ℝ}

theorem table {ι : Type} [Fintype ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hlim : HasFieldLimit atTop (fun i => law ν S z (a i)) μ)
    (hm : RepresentsCompactMoments μ K)
    (hgap : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < R)
    (A : Table ι) (hA : A.compact)
    (hout : ∀ j k y, y ∈ tsupport ⇑((A.term j).f k) → R < radius y ∧ y 0 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (κ : Type) (_ : Fintype κ) (B : Table κ), B.compact ∧ Separate B ∧
      (∀ j k y, y ∈ tsupport ⇑((B.term j).f k) → R < radius y ∧ y 0 ≠ 0) ∧
      ∀ᶠ i in atTop, ∀ q, (Outside q (r i) ∨ q = ν) →
        Cube.l2 q.toMeasure (Cap.read S z (a i) A - Cap.read S z (a i) B) ≤ ε := by
  let T : Finset ι := Finset.univ
  let δ := ε / ((T.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let D j := max 1 |A.coeff j|
  have hD (j) : 0 < D j := zero_lt_one.trans_le (le_max_left _ _)
  choose p hp using fun j k => Cover.exists_filling (hA j) k
  have hu (j) := block hν hS hlim hm hgap (hA j) (fun k y hy => (hout j k y hy).1)
    (p j) (hp j) (pow_pos (div_pos hδ (hD j)) 2)
  obtain ⟨n,hn⟩ := (eventually_all.mpr hu).exists
  let I := Σ j, ↥((p j n).kept (A.term j).n)
  let B : Table I := ⟨fun u => (p u.1 n).term (A.term u.1) u.2.val,fun u => A.coeff u.1⟩
  have hv (φ : Field 2) :
      B.value φ = ∑ j, A.coeff j * (p j n).retained (A.term j) φ := by
    rw [Table.value,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Cover.retained,Finset.mul_sum,← Finset.sum_attach ((p j n).kept (A.term j).n),
      Finset.attach_eq_univ]
  refine ⟨I,inferInstance,B,fun u => (p u.1 n).term_compact (hA u.1) _,
    fun u => (p u.1 n).term_apart (hA u.1) u.2.property,
    fun u k y hy => hout u.1 k y ((p u.1 n).term_support (hA u.1) u.2.val k hy),?_⟩
  filter_upwards [eventually_all.mpr hn] with i hi q hq
  let f (j : ι) : Observable := fun σ => sample S z (a i) (A.term j) σ -
    (p j n).retained (A.term j) (field S z (a i) σ)
  let g (j : ι) : Observable := fun σ => A.coeff j * f j σ
  have hf (j) : Continuous (f j) :=
    (sample_continuous hS _ (hA j)).sub (continuous_finsetSum _ fun v _ =>
      sample_continuous hS _ ((p j n).term_compact (hA j) v))
  have he : Cap.read S z (a i) A - Cap.read S z (a i) B = fun σ => ∑ j ∈ T, g j σ := by
    funext σ
    change A.value _ - B.value _ = _
    rw [hv,Table.value,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  rw [he]
  refine Cut.l2_sum_le q T g (fun j => .of_continuous (continuous_const.mul (hf j)))
    hε.le (fun j _ => ?_)
  have hsq : (∫ σ, f j σ ^ 2 ∂q.toMeasure) ≤ (δ / D j)^2 := hi j q hq
  have hcoeff : A.coeff j ^ 2 ≤ D j ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  change (∫ σ, (A.coeff j * f j σ) ^ 2 ∂q.toMeasure) ≤ δ^2
  simp only [mul_pow,integral_const_mul]
  exact (mul_le_mul hcoeff hsq (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).trans_eq
    (by rw [← mul_pow,mul_comm (D j),div_mul_cancel₀ _ (hD j).ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Density
end
