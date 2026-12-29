module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Truncation

/-! Dual estimates test the first row against each exterior magnetic
row. Only the exterior test is clipped at finite mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2
open Stress (ConformalLaw)
open Stress.Fixed.Construction.WallGate.Thin.Law
  (trim continuous_trim trim_le trim_le_abs trim_eventually)

def Dual (μ : FieldLaw 2) (Δ : ℝ) (s : Spacing) (X : Row) (B : ℝ) : Prop :=
  ∀ Y : Row, Y.localCell → Y.square μ →
    |Row.pair μ X (Y.remote Δ s)| ≤ B * Real.sqrt (Row.pair μ Y Y)

variable {l : Filter ℕ} {D : ℕ → ℕ} {μ : FieldLaw 2} {ν : State} {S : LatticeFamily}
    {F H : ℕ → Ω → ℝ} {X U : Row} {a : ℕ → ℝ} {b : ℝ}

theorem Paired.sub (h : Paired ν S l D μ F X) (g : Paired ν S l D μ H U)
    (hS : IsRawField S) (hx : X.square μ) (hu : U.square μ)
    (hf : ∀ k, Continuous (F k)) (hh : ∀ k, Continuous (H k)) (ha : Tendsto a l (𝓝 b)) :
    Paired ν S l D μ (fun k σ => F k σ - a k * H k σ) (remainder X U b) := by
  intro G
  have hg (k) := G.continuous.comp (continuous_sample ν hS (D k))
  have hi {Y : Row} (hy : Y.square μ) :
      Integrable (fun ω => Y.apply ω * G ω) μ.toMeasure :=
    (((memLp_two_iff_integrable_sq Y.continuous_apply.aestronglyMeasurable).mpr
      hy).integrable (by norm_num)).mul_bdd G.continuous.aestronglyMeasurable
      (.of_forall G.norm_coe_le_norm)
  simp_rw [remainder_apply,sub_mul,mul_assoc]
  rw [integral_sub (hi hx) ((hi hu).const_mul b),integral_const_mul]
  refine ((h G).sub (ha.mul (g G))).congr fun k => ?_
  have hi₁ := ((hf k).mul (hg k)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hi₂ := ((hh k).mul (hg k)).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  erw [integral_sub hi₁ (hi₂.const_mul _),integral_const_mul]
  rfl

def truncated (Y : Row) (n : ℕ) : Field 2 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => trim n (Y.apply ω))
    ((continuous_trim n).comp Y.continuous_apply) n
    (fun _ => (Real.norm_eq_abs _).trans_le (trim_le ..))

theorem pair_limit {Y : Row} (hx : X.square μ) (hy : Y.square μ) :
    Tendsto (fun n => ∫ ω, X.apply ω * truncated Y n ω ∂μ.toMeasure) atTop
      (𝓝 (Row.pair μ X Y)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => |X.apply ω * Y.apply ω|)
    (fun n => (X.continuous_apply.mul (truncated Y n).continuous).aestronglyMeasurable)
    (hx.product hy).abs ?_ ?_
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (trim_le_abs _ _) (abs_nonneg _)
  filter_upwards with ω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [trim_eventually (Y.apply ω)] with n hn
  exact congrArg (X.apply ω * ·) hn.symm

theorem truncated_square {Y : Row} (hy : Y.square μ) (n : ℕ) :
    (∫ ω, truncated Y n ω ^ 2 ∂μ.toMeasure) ≤ Row.pair μ Y Y := by
  rw [Row.pair_self]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hy (.of_forall fun ω => ?_)
  exact sq_le_sq.mpr (trim_le_abs n _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
