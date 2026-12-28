module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed

/-! # One translated spin in the reflected norm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (axisReflection exists_dist_eq_coord)
open Shell (mirror)

variable {ν : Grid.Law} {r s l : ℕ} {u : Site}

def unit (ν : Grid.Law) (r : ℕ) := Real.sqrt (NonGaussian.Threshold.boxDensity ν r)

def price (ν : Grid.Law) (r : ℕ) := Real.sqrt ((r:ℝ) * boxSum ν r)

theorem unit_nonneg (ν : Grid.Law) (r : ℕ) : 0 ≤ unit ν r := Real.sqrt_nonneg _

theorem price_nonneg (ν : Grid.Law) (r : ℕ) : 0 ≤ price ν r := Real.sqrt_nonneg _

theorem price_mono (hν : IsFreeBoundaryState betaChi ν) : Monotone (price ν) := by
  intro a b h
  exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr h) (NonGaussian.Threshold.boxSum_mono hν h)
    (NonGaussian.Threshold.boxSum_pos hν a).le (Nat.cast_nonneg _))

theorem price_eq (ν : Grid.Law) (hr : 1 ≤ r) :
    price ν r = (r:ℝ)^2 * unit ν r := by
  unfold price unit NonGaussian.Threshold.boxDensity
  rw [← Real.sqrt_sq (sq_nonneg (r:ℝ)), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  have h : 0 < (r:ℝ) := by positivity
  field_simp

theorem norm_integer (u : Site) : ∃ l : ℕ, ‖u‖ = (l:ℝ) := by
  obtain ⟨i,hi⟩ := exists_dist_eq_coord u 0
  rw [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero,← Int.cast_abs,
    Int.abs_eq_natAbs,Int.cast_natCast] at hi
  exact ⟨_,hi⟩

theorem continuous_field (x : Site) (j : Fin 2) : Continuous (field x j) :=
  (EuclideanSpace.proj j).continuous.comp (continuous_apply x).subtypeVal

theorem depends_field (j : Fin 2) (hu : u ∈ box l) :
    DependsOn (field u j) (box l : Set Site) := fun _ _ h =>
  congrArg (fun x : Spin 2 => x.val j) (h u hu)

theorem field_support (ν : Grid.Law) (j : Fin 2) : Displacement.InBox ν 0 (field 0 j) := by
  have hb : IsBoundedObservable (field 0 j) := coordinate_bounded _ _
  exact ⟨hb.1,(memLp_two_iff_integrable_sq hb.1.aestronglyMeasurable).mpr
    ((Grid.bounded_sq hb).integrable ν),depends_field j (Displacement.origin_mem _)⟩

def constant : ℝ := Real.sqrt (pointDecayConstant * (2:ℝ)^3)

theorem constant_pos : 0 < constant := by
  have := pointDecayConstant_pos
  unfold constant
  positivity

theorem spin_mirror (hν : IsFreeBoundaryState betaChi ν) (hs : 2 ≤ s) (j : Fin 2) :
    mirror ν (field 0 j) (s/2) ≤ constant * unit ν s := by
  let y := axisReflection 2 (2 * (↑(s/2:ℕ) : ℤ)) (0:Site)
  have hy : (s:ℝ) ≤ ((2:ℕ):ℝ) * ‖y‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm y 2) (Nat.cast_nonneg _))
    simp only [y, axisReflection, Function.update_self, Pi.zero_apply, sub_zero,
      Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (show (s:ℤ) ≤ 2 * |2 * (↑(s/2:ℕ) : ℤ)| by
      rw [abs_of_nonneg (by positivity)]
      omega)
  have hb := NonGaussian.Threshold.twoPoint_le_density hν (by omega : 0 < s) (by decide : 0 < 2) hy
  have he := (NonGaussian.Threshold.reflected hν).2.1.coordinate_pair
    (NonGaussian.Threshold.reflected hν).1.stationary j 0 y
  rw [sub_zero,show ((2 : ℕ+) : ℝ) = 2 by norm_num] at he
  change Real.sqrt (∫ σ, (σ 0).val j * (σ y).val j ∂ν.toMeasure) ≤ _
  rw [he,constant,unit,← Real.sqrt_mul (by have := pointDecayConstant_pos; positivity)]
  refine Real.sqrt_le_sqrt (le_trans ?_ (by simpa only [Nat.cast_ofNat] using hb))
  exact div_le_self (NonGaussian.Threshold.twoPoint_nonneg hν y) one_le_two

def slope : ℝ := 3 * Displacement.rate * constant

theorem slope_pos : 0 < slope := by
  have := Displacement.rate_pos
  unfold slope
  exact mul_pos (by positivity) constant_pos

/-- With the full displacement in the mirror estimate the initial
support radius may be chosen proportional to its length. -/
theorem difference_mirror (hν : IsFreeBoundaryState betaChi ν)
    (hu : u ∈ box l) (hl : 8*l ≤ s) (hs : 2 ≤ s) (hr : s ≤ r) (j : Fin 2) :
    (s:ℝ)^3 * mirror ν (field 0 j - field u j) s ≤ slope * l * price ν r := by
  have hd := Displacement.change_le hν (field_support ν j) (by omega) hl (by omega) hu
  have ht : QFTInfra.LatticeMaximalCorrelation.shift u (field 0 j) = field u j := by
    funext σ
    change (σ (u+0)).val j = (σ u).val j
    rw [add_zero]
  have hn := Shell.mirror_smul ν (field u j - field 0 j) (-1) s
  rw [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] at hn
  rw [ht] at hd
  have hk := Displacement.rate_pos
  rw [hn]
  refine (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (spin_mirror hν hs j)
    (by positivity))) (by positivity)).trans ?_
  have hp := slope_pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_mono hν hr)
    (show 0 ≤ slope * (l:ℝ) by positivity))
  rw [price_eq ν (by omega : 1 ≤ s), slope]
  have hsp : 0 < (s:ℝ) := by positivity
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
