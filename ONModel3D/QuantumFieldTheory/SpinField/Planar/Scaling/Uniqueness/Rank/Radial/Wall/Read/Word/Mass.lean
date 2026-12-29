module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The cell masses are bounded by the full nonnegative Riemann sums.
Taking their limits at fixed time leaves exactly the primary power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Critical.Interaction MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond.Single
open Stress (magneticExtension)
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom radial radial_eq interior_of_valid)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)
open Thermal.Dose.Neutral.Fourier (Label cosine product leg)
open Thermal.Dose.Leg (Geometry)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {m k : ℕ} {g : Fin m → RealTest} {s : Spacing}

open Thermal.Infrared hiding sample
open Thermal.Bond (D D_pos)
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

private theorem integral_place (d : ℝ) (s : Spacing) (v : RealTest) :
    (∫ x, placeTest d s 0 v x) = s.val ^ d * (∫ x, v x) := by
  have he (x : Point 2) : (Dilation.space s).symm x = s.val⁻¹ • x := rfl
  have hs := s.property
  simp only [placeTest_apply,sub_zero,he]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => v x) s.val⁻¹,
    Module.finrank_fin_fun,smul_eq_mul]
  norm_num only [show 2+1 = 3 by decide,inv_pow,inv_inv,abs_of_pos (pow_pos hs 3)]
  rw [← mul_assoc,← Real.rpow_natCast s.val 3,← Real.rpow_add hs]
  simp

private theorem sum_bound (z : Spacing → Spacing) (a : Spacing) (W : Finset Site)
    (g : Fin m → RealTest) (hp : ∀ i x, 0 ≤ g i x) (l : Fin m) :
    ∑ x ∈ W, price z a g l x ≤ (z a).val * gridMass a (g l) := by
  have hs : HasSum (price z a g l) ((z a).val * gridMass a (g l)) := by
    refine ((gridMass_hasSum a (g l)).mul_left (z a).val).congr_fun fun x => ?_
    rw [price,samplePoint_inverseMesh]
    rw [← mul_assoc,mul_comm (z a).val]
    rfl
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum W fun x _ =>
    mul_nonneg (mul_nonneg (pow_nonneg a.property.le _) (z a).property.le) (hp ..)

theorem mass (_hν : IsFreeBoundaryState betaChi ν) (_hS : IsRawField S) (_hf : f ≠ 0)
    (_hw : Equator.Rigid.Measured ν S f) (h : Uniqueness.Realizes ν S f u Q)
    (hh : 0 < gain Q) (hg : Valid g) (hp : ∀ i x, 0 ≤ g i x)
    (W : ℕ → ℕ → Finset Site) :
    ∃ C > (0:ℝ), ∀ j : ℕ, ∀ᶠ i in atTop, ∀ l : Fin m,
      let a := reciprocal (u i) (h.pos i)
      let s := clock j
      let z := scale ν S f Q hh
      let d := dimension f Q
      ∑ x ∈ W j i, price z a (image d s g) l x ≤ C * ((z a).val * s.val^d) := by
  let d := dimension f Q
  let B (l : Fin m) := ∫ x, placeTest d quarter 0 (kelvin d (g l)) x
  let C := 1 + ∑ l, |B l|
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,fun j => ?_⟩
  let s := clock j
  let a (i) := reciprocal (u i) (h.pos i)
  let z := scale ν S f Q hh
  have hb (l : Fin m) : B l < C :=
    (le_abs_self _).trans_lt ((Finset.single_le_sum (f := fun l => |B l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans_lt (lt_one_add _))
  have hu (l : Fin m) : ∀ᶠ i in atTop, gridMass (a i) (image d s g l) ≤ s.val ^ d * C := by
    refine (tendsto_gridMass (vanishing_reciprocal h.strict h.pos) (image d s g l)).eventually_le_const ?_
    rw [image,integral_place]
    exact mul_lt_mul_of_pos_left (hb l) (Real.rpow_pos_of_pos s.property _)
  filter_upwards [eventually_all.mpr hu] with i hi l
  exact (sum_bound z (a i) (W j i) _ (fun l => (image_window d s hg hp l).2) l).trans
    ((mul_le_mul_of_nonneg_left (hi l) (z (a i)).property.le).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
