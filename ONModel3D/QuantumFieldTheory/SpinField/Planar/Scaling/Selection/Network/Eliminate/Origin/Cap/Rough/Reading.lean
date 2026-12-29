module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Rough.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Window (Block Table)
open Stress.Fixed.Gap.Report (Outside)
open Point.Trim (sample sample_continuous)
open Recovery.Strong.Mesh (field)
open QFTInfra.Foundation

local notation "Ω" => SpinConfiguration 2
variable {S : LatticeFamily} {z : Spacing → Spacing} {a : Spacing} {R : ℝ} {r : ℕ}
    {ι : Type} [Fintype ι] {A : Table ι}

abbrev read (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (A : Table ι) : Observable := A.value ∘ field S z a

theorem continuous_read (hS : IsRawField S) (hA : A.compact) :
    Continuous (read S z a A) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul (sample_continuous hS a (hA j))

theorem reads (hS : IsRawField S) (hA : A.compact) {U : Set Site}
    (hs : ∀ i j x, position a x ∈ tsupport ⇑((A.term i).f j) → x ∈ U) :
    DependsOn (read S z a A) U := by
  classical
  intro σ τ he
  unfold read Function.comp Table.value
  refine Finset.sum_congr rfl fun i _ => congrArg (A.coeff i * ·) ?_
  unfold Block.value
  refine Finset.prod_congr rfl fun j _ => ?_
  let b := A.term i
  let f := b.tests j
  let Y := (finite_position_support a (b.tests_compact (hA i) j)).toFinset
  have hY (x : Site) (hx : x ∉ Y) : f (position a x) = 0 := by
    by_contra! hne
    exact hx ((finite_position_support a (b.tests_compact (hA i) j)).mem_toFinset.mpr hne)
  have hU (x : Site) (hx : x ∈ Y) : x ∈ U := by
    have hn := (finite_position_support a (b.tests_compact (hA i) j)).mem_toFinset.mp hx
    apply hs i j x
    by_contra h
    apply hn
    change b.f j (position a x) • EuclideanSpace.single (b.l j) (1 : ℝ) = 0
    rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  change (z a).val * S a σ f = (z a).val * S a τ f
  rw [ContactGrid.raw_evaluation hS z hY, ContactGrid.raw_evaluation hS z hY]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y hy => by rw [he y (hU y hy)]

theorem outside (hS : IsRawField S) (hA : A.compact)
    (hout : ∀ i j y, y ∈ tsupport ⇑((A.term i).f j) → R < radius y)
    (ha : 16 * (a.val * (r : ℝ)) < R) :
    DependsOn (read S z a A) {y | y - (0 : Site) ∉ box (8 * r)} := by
  refine reads hS hA fun i j x hx => ?_
  simp only [Set.mem_ofPred_eq, sub_zero]
  exact fun h => (hout i j _ hx).not_gt (position_lt ha h)

theorem above (hS : IsRawField S) (hA : A.compact)
    (hout : ∀ i j y, y ∈ tsupport ⇑((A.term i).f j) → R < y 2)
    (ha : 16 * (a.val * (r : ℝ)) < R) :
    DependsOn (read S z a A) {y : Site | ((8*r+1:ℕ) : ℤ) ≤ y 2} := by
  refine reads hS hA fun i j x hx => ?_
  have h : 16 * (a.val * (r : ℝ)) < a.val * (x 2 : ℝ) := ha.trans (hout i j _ hx)
  have hh : ((8*r:ℕ):ℝ) < (x 2 : ℝ) := by
    apply lt_of_mul_lt_mul_left _ a.property.le
    push_cast
    nlinarith only [h, mul_nonneg a.property.le (Nat.cast_nonneg (α := ℝ) r)]
  have : ((8*r:ℕ):ℤ) < x 2 := by exact_mod_cast hh
  simp only [Set.mem_ofPred_eq]
  omega

theorem abs_mean (q : ProbabilityMeasure Ω) {Y : Observable} (hY : Continuous Y) :
    ∫ σ, |Y σ| ∂q.toMeasure ≤ Cube.l2 q.toMeasure Y :=
  Real.le_sqrt_of_sq_le (integral_abs_sq_le q hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
