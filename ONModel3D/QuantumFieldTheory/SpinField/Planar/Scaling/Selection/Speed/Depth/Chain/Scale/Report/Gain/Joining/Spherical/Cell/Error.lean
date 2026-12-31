module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery

/-! Read the marker discrepancy on the actual field. One magnetic square dominates the whole sequence of readers with bounded coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}

def value (W : Reader (A × Tag.Bits)) (j : Fin 2) (ω : Field 2) :=
  (W.law ω).mean (Tag.mark j)

theorem value_measurable (W : Reader (A × Tag.Bits)) (j : Fin 2) :
    Measurable (value W j) :=
  Finset.measurable_sum _ fun a _ => (W.measurable a).mul measurable_const

theorem value_le (W : Reader (A × Tag.Bits)) (j : Fin 2) (ω : Field 2) :
    |value W j ω| ≤ 1 :=
  Law.abs_mean_bound _ fun _ => (Tag.abs_mark ..).le

def spin (ψ : RealTest) (j : Fin 2) (ω : Field 2) := ω (componentTest (N := 2) j ψ)

theorem spin_continuous (ψ : RealTest) (j : Fin 2) : Continuous (spin ψ j) :=
  continuous_eval_const _

theorem error_measurable (ψ : RealTest) (W : Reader (A × Tag.Bits)) (c : ℝ) (j : Fin 2) :
    Measurable (error ψ W c j) :=
  (value_measurable W j).sub (measurable_const.mul (spin_continuous ψ j).measurable)

def major (ψ : RealTest) (j : Fin 2) (b : ℝ) (ω : Field 2) := 1 + b * |spin ψ j ω|

theorem major_mem (h : MemLp (spin ψ j) 2 Q.toMeasure) (b : ℝ) :
    MemLp (major ψ j b) 2 Q.toMeasure := (memLp_const (1:ℝ)).add (h.norm.const_mul b)

theorem error_le (W : Reader (A × Tag.Bits)) (ψ : RealTest) (j : Fin 2) (hb : |c| ≤ b)
    (ω : Field 2) : |error ψ W c j ω| ≤ major ψ j b ω := by
  refine (abs_sub _ _).trans (add_le_add (value_le W j ω) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

theorem error_mem (h : MemLp (spin ψ j) 2 Q.toMeasure) (W : Reader (A × Tag.Bits)) (c : ℝ) :
    MemLp (error ψ W c j) 2 Q.toMeasure := by
  refine (major_mem h |c|).mono' (error_measurable ..).aestronglyMeasurable ?_
  exact .of_forall fun ω => (Real.norm_eq_abs _).trans_le (error_le W ψ j le_rfl ω)

theorem error_limit {V : ℕ → Reader (A × Tag.Bits)} {x : ℕ → ℝ}
    (hv : Approaches Q V W) (hx : Tendsto x atTop (𝓝 c)) (ψ : RealTest) (j : Fin 2) :
    ∀ᵐ ω ∂Q.toMeasure, Tendsto (fun n => error ψ (V n) (x n) j ω) atTop
      (𝓝 (error ψ W c j ω)) := by
  filter_upwards [hv] with ω hω
  exact (tendsto_finsetSum _ fun a _ => (hω a).mul_const (Tag.mark j a)).sub
    (hx.mul_const (spin ψ j ω))

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
