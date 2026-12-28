module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! The smooth readout is exactly a finite list of evaluations of
the original magnetic field. Each tile uses the same tests,
translated by its integer index in the physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics NonGaussian Critical Scaling QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Piece (Row Vector Heights)
open Block (width)
open Quantize (Plan)
open Smooth.Exterior (information core)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {q r L : ℕ}
    {t m : ℝ} {f : Row q r → RealTest}

def mesh (L : ℕ) := reciprocal (width L) (Block.width_pos _)

def scale (ν : ProbabilityMeasure Ω) (L : ℕ) :=
  Real.sqrt ((width L : ℝ)^3 / boxSum ν (width L))

def translate (i : Site) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.compSubConstCLM ℝ (fun j => (i j : ℝ))

def vector (f : Row q r → RealTest) (ω : Field 2) : Vector q r :=
  fun k => factor (radius q r) * ω (componentTest k.2 (f k.1))

theorem scale_pos (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) : 0 < scale ν L :=
  Real.sqrt_pos.mpr (div_pos (pow_pos (Nat.cast_pos.mpr (Block.width_pos _)) _)
    (Threshold.boxSum_pos hν _))

theorem continuous_vector (f : Row q r → RealTest) : Continuous (vector f) :=
  continuous_pi fun _ => continuous_const.mul (continuous_eval_const _)

theorem vector_local (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) :
    Measurable[information (core (1/2))] (vector f) := by
  let _ : MeasurableSpace (Field 2) := information (core (1/2))
  refine Measurable.of_eval fun k => measurable_const.mul
    (Smooth.Exterior.evaluate (f := componentTest k.2 (f k.1)) ?_)
  intro x hx
  have he : f k.1 x = 0 := by
    by_contra h
    have hl := Metric.mem_ball.mp (hf.strict hq hr k.1 (subset_tsupport _ h))
    rw [dist_zero_right] at hl
    exact hx hl.le
  rw [componentTest_apply (N := 2) k.2,he,zero_smul]

theorem point_zero (L : ℕ) (i x : Site) :
    location (mesh L) x - (fun j => (i j : ℝ)) = point 0 L i x := by
  have hp : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  funext j
  change (width L : ℝ)⁻¹ * (x j:ℝ) - (i j:ℝ) =
    (width L : ℝ)⁻¹ * ((x j - Block.center 0 L i j : ℤ):ℝ)
  rw [Block.center,zero_add,Pi.smul_apply,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast]
  field_simp

theorem volume_scale (ν : ProbabilityMeasure Ω) (L : ℕ) (V : ℝ) :
    V * (scale ν L * (mesh L).val ^ 3) = unit ν L V := by
  have hp : 0 < (width L : ℝ)^3 := pow_pos (Nat.cast_pos.mpr (Block.width_pos _)) _
  change V * (scale ν L * (width L : ℝ)⁻¹ ^ 3) = _
  rw [scale,Real.sqrt_div hp.le,inv_pow,div_eq_mul_inv,unit]
  have he := Real.sq_sqrt hp.le
  have hh := (Real.sqrt_pos.mpr hp).ne'
  rw [show ((width L : ℝ)^3)⁻¹ = (Real.sqrt ((width L : ℝ)^3))⁻¹ ^ 2 by
    rw [inv_pow,he]]
  field_simp

theorem sample (ν : ProbabilityMeasure Ω) (hS : IsRawField S)
    (hf : Shape t f) (hq : 0 < q) (hr : 0 < r) (L : ℕ) (i : Site) (σ : Ω) :
    vector f ((scale ν L • S (mesh L) σ).comp (translate i)) = read ν 0 L f i σ := by
  funext k
  let V := factor (radius q r)
  let g := translate i (componentTest k.2 (f k.1))
  have h : HasSum (fun x : Site => unit ν L V * f k.1 (point 0 L i x) * (σ x).val k.2)
      (V * (scale ν L * S (mesh L) σ g)) := by
    refine ((((hS (mesh L)).2 σ g).mul_left (scale ν L)).mul_left V).congr_fun fun x => ?_
    simp only [g,translate,SchwartzMap.compSubConstCLM_apply,mul_one]
    symm
    change V * (scale ν L * ((mesh L).val ^ 3 *
      inner ℝ (componentTest (N := 2) k.2 (f k.1) (location (mesh L) x - (fun j => (i j : ℝ))))
        (σ x).val)) = _
    rw [point_zero,inner_componentTest (N := 2) k.2,← volume_scale]
    ring
  refine h.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  have he : f k.1 (point 0 L i x) = 0 := by
    by_contra hn
    exact hx (hf.owned hq hr hn)
  rw [he,mul_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
