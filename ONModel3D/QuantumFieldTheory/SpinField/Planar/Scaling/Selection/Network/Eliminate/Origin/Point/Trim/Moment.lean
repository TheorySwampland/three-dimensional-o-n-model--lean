module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard

/-! A compact nonnegative test majorizes each lattice coefficient in the
exterior second moment. Its full-volume moment remains bounded. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed.Gap.Report (Outside)
open Stress.Fixed.Construction.ContactGrid
open Equator.Rigid (axialUnit axialUnit_limit Growth)
open QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {r : ℕ → ℕ} {R : ℝ}

private theorem sample_moment (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (b : Block) (q : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, sample S z a b σ ∂q.toMeasure) = mixedMoment (law q S z a) b.tests := by
  rw [law, (lattice_scaled hS z).mixedMoment_map]
  rfl

private theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {q : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} (hq : Outside q r)
    (z : Spacing → Spacing) {a : Spacing} (ha : 16 * (a.val * (r : ℝ)) < 1)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y)
    {g : Fin b.n → RealTest} (hg : ∀ j, HasCompactSupport ⇑(g j))
    (hdom : ∀ j y, |b.f j y| ≤ g j y) :
    (∫ σ, sample S z a b σ ∂q.toMeasure) ≤
      mixedMoment (law ν S z a) (fun j => componentTest (N := 2) 0 (g j)) := by
  obtain ⟨φ, hφ, hq'⟩ := hq
  rw [sample_moment hS, show b.tests = (fun j => componentTest (N := 2) (b.l j) (b.f j)) from rfl,
    magnetic_moment q hS z a b.l hb]
  refine LE.le.trans_eq ?_ (magnetic_moment ν hS z a (fun _ : Fin b.n => 0) hg).symm
  simp only [spinGrid, one_mul, gridSum]
  refine Summable.tsum_le_tsum (fun y => ?_)
    (summable_weight a (compact_magneticWeight hb) _) (summable_weight a (compact_magneticWeight hg) _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a.property.le _)
  have hk := spinKernel_nonneg (NonGaussian.Threshold.reflected hν).2.2 z a (fun _ : Fin b.n => 0) y
  have hw : |magneticWeight b.f (position a ∘ y)| ≤ magneticWeight g (position a ∘ y) := by
    rw [magneticWeight, magneticWeight, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hdom j _
  by_cases he : magneticWeight b.f (position a ∘ y) = 0
  · rw [he, zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans hw) hk
  have hy (j : Fin b.n) : y j - 0 ∉ box (8 * r) := by
    rw [sub_zero]
    intro hj
    have hne : b.f j (position a (y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp he j (Finset.mem_univ j)
    exact (hout j _ (subset_tsupport _ hne)).not_gt (box_radius ha hj)
  have hker := spinKernel_outside_le hν hφ hq' hy z a b.l
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hw hker (abs_nonneg _) ((abs_nonneg _).trans hw)

private theorem envelope (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ ∀ y, |f y| ≤ g y := by
  obtain ⟨L, _, hL⟩ := hf.isBounded.exists_pos_norm_le
  obtain ⟨D, hD, hD'⟩ := (hf.image f.continuous).isBounded.exists_pos_norm_le
  obtain ⟨g, hg, hgn, hgd⟩ := Gap.Report.smooth_majorant L D hD.le
  refine ⟨g, hg, fun y => ?_⟩
  by_cases hy : y ∈ tsupport ⇑f
  · have hn : ‖f y‖ ≤ D := hD' _ ⟨y, hy, rfl⟩
    exact ((Real.norm_eq_abs _).ge.trans hn).trans (hgd y (hL y hy))
  · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
    exact hgn y

/-- One bound holds on every exterior free limit, on every sufficiently
fine mesh in the realizing sequence. -/
theorem second_moment (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R)) (hR : R < 1 / 64)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → 1 < radius y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in atTop, ∀ q, Outside q (r i) →
      (∫ σ, sample S (axialUnit hν) (a i) b σ ^ 2 ∂q.toMeasure) ≤ B := by
  let d := b.join b
  have hd : d.compact := Block.compact_join hb hb
  have hdo (j : Fin d.n) (y : Point 2) (hy : y ∈ tsupport ⇑(d.f j)) : 1 < radius y := by
    change Fin (b.n + b.n) at j
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) j hy
    · exact hout k y (by simpa only [d, Block.join, Fin.append_left] using hk)
    · exact hout k y (by simpa only [d, Block.join, Fin.append_right] using hk)
  choose g hg hgd using fun j => envelope (d.f j) (hd j)
  obtain ⟨_, hgrowth⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨a, ha, hl⟩
  let G : Fin d.n → SpinTest 2 := fun j => componentTest (N := 2) 0 (g j)
  let L := mixedMoment (Equator.Rigid.normalizedLaw Q) G
  have hconv : Tendsto (fun i => mixedMoment (law ν S (axialUnit hν) (a i)) G) atTop (𝓝 L) :=
    ((axialUnit_limit hν hS hp ha hl (hgrowth.unit hν hS hp hQ)).2 d.n G).2.2
  refine ⟨|L| + 1, by positivity, ?_⟩
  have hsmall : ∀ᶠ i in atTop, 16 * ((a i).val * (r i : ℝ)) < 1 :=
    (hr.const_mul (16 : ℝ)).eventually_lt_const (by nlinarith only [hR])
  filter_upwards [hsmall, hconv.eventually_lt_const ((le_abs_self L).trans_lt (lt_add_one _))]
    with i hi hmi q hq
  have hc := comparison hν hS hq (axialUnit hν) hi d hd hdo hg hgd
  have he (σ : SpinConfiguration 2) :
      sample S (axialUnit hν) (a i) d σ = sample S (axialUnit hν) (a i) b σ ^ 2 := by
    simp only [d, sample, Block.value_join, pow_two]
  simp only [he] at hc
  exact hc.trans hmi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim
