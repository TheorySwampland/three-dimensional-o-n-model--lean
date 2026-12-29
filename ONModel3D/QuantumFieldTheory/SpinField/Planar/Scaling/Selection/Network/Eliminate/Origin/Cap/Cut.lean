module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Reading

/-! Use the same coordinate cutoff in every slot of a magnetic table.
The resulting polynomial stays exterior and has small lattice error. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed
open QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (Block Table)
open Stress.Fixed.Gap.Report (Outside)
open Equator.Rigid (Measured axialUnit)
open Point.Trim (sample sample_continuous)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R₀ R : ℝ}

theorem table_compact {ι : Type} {A : Table ι} (hA : A.compact) (n : ℕ) :
    (A.map (trim n)).compact :=
  fun i j => trim_compact n (hA i j)

theorem table_support {ι : Type} {A : Table ι} (hA : A.compact) (n : ℕ)
    (i : ι) (j : Fin (A.term i).n) :
    tsupport ⇑(((A.map (trim n)).term i).f j) ⊆
      tsupport ⇑((A.term i).f j) ∩ {x : Point 2 | x 0 ≠ 0} :=
  fun _ hx => ⟨(trim_tsupport n (hA i j) hx).1, trim_off_plane n (hA i j) hx⟩

/-- One cutoff index works for the whole table and all exterior free
laws on each sufficiently fine lattice. -/
theorem table {ι : Type} [Fintype ι] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R₀))
    (hgap : 16 * R₀ < R) (A : Table ι) (hA : A.compact)
    (hout : ∀ i j x, x ∈ tsupport ⇑((A.term i).f j) → R < radius x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ q, (Outside q (r i) ∨ q = ν) →
      Cube.l2 q.toMeasure (Cap.read S (axialUnit hν) (a i) A -
        Cap.read S (axialUnit hν) (a i) (A.map (trim n))) ≤ ε := by
  let T : Finset ι := Finset.univ
  let δ := ε / ((T.card : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let D (j : ι) := max 1 |A.coeff j|
  have hD (j : ι) : 0 < D j := zero_lt_one.trans_le (le_max_left _ _)
  have hcut (j : ι) := block hν hS hp hw ha hl hr hgap (A.term j) (hA j) (hout j)
    (div_pos hδ (hD j))
  filter_upwards [eventually_all.mpr hcut] with n hn
  filter_upwards [eventually_all.mpr hn] with i hi q hq
  let f (j : ι) : Observable := fun σ => sample S (axialUnit hν) (a i) (A.term j) σ -
    sample S (axialUnit hν) (a i) ((A.term j).map (trim n)) σ
  let g (j : ι) : Observable := fun σ => A.coeff j * f j σ
  have he :
      Cap.read S (axialUnit hν) (a i) A - Cap.read S (axialUnit hν) (a i) (A.map (trim n)) =
        fun σ => ∑ j ∈ T, g j σ := by
    funext σ
    simp only [Pi.sub_apply, Cap.read, Function.comp_apply, Table.value, Table.map, g, f, sample, T,
      mul_sub, Finset.sum_sub_distrib]
  rw [he]
  refine l2_sum_le q T g (fun j => .of_continuous (continuous_const.mul ?_)) hε.le (fun j _ => ?_)
  · exact (sample_continuous hS _ (hA j)).sub
      (sample_continuous hS _ (table_compact hA n j))
  · have hraw := hi j q hq
    change Real.sqrt (∫ σ, f j σ ^ 2 ∂q.toMeasure) ≤ δ / D j at hraw
    have hnon : 0 ≤ ∫ σ, f j σ ^ 2 ∂q.toMeasure := integral_nonneg fun _ => sq_nonneg _
    have hsq : (∫ σ, f j σ ^ 2 ∂q.toMeasure) ≤ (δ / D j) ^ 2 :=
      (Real.sq_sqrt hnon).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hraw 2)
    have hcoeff : A.coeff j ^ 2 ≤ D j ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    change (∫ σ, (A.coeff j * f j σ) ^ 2 ∂q.toMeasure) ≤ δ ^ 2
    simp only [mul_pow, integral_const_mul]
    exact (mul_le_mul hcoeff hsq hnon (sq_nonneg _)).trans_eq
      (by rw [← mul_pow, mul_comm (D j), div_mul_cancel₀ _ (hD j).ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Cut
