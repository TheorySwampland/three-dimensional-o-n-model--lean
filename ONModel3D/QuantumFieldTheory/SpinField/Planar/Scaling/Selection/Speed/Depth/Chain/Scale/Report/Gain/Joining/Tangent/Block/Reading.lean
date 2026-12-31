module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tangent
import Mathlib.Tactic.Positivity

/-! The same two-color mean reads the projected row and the
deterministic input to the masked table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Selection.Letter.Packet.Field
open UniqueCFT.Report (Law)
open Sphere (Row remainder remainder_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A : Type} [Fintype A] {P Q : Reader (A × Tag.Bits)}
    {j : Fin 2} {X Y : Row} {μ : FieldLaw 2} {ψ : RealTest}

theorem bounded (hx : Marks P j X) : X.bounded := by
  intro ω
  rw [← hx.2]
  exact Law.abs_mean_bound _ fun _ => (Tag.abs_mark ..).le

theorem second (hx : Marks P j X) (μ : FieldLaw 2) :
    X.square μ ∧ Row.pair μ X X ≤ 1 := by
  have hb := bounded hx
  have hi := hb.square μ
  rw [Row.pair_self]
  refine ⟨hi,(integral_mono hi (integrable_const 1) (fun ω => ?_)).trans_eq (by simp)⟩
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (hb ω)

theorem square_integrable {A : Type} [Fintype A] (μ : FieldLaw 2) (P Q : Reader A) :
    Integrable (fun ω => Variation (signed P Q) ω ^ 2) μ.toMeasure := by
  have hm : Measurable (Variation (signed P Q)) :=
    Finset.measurable_sum _ fun b _ => ((P.measurable b).sub (Q.measurable b)).abs
  refine (integrable_const ((2:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (variation_nonneg _ _) (discrepancy _ _) _

theorem difference (μ : FieldLaw 2) (hx : Marks P j X) (hy : Marks Q j Y) :
    Row.pair μ (remainder X Y 1) (remainder X Y 1) ≤
      ∫ ω, Variation (signed P Q) ω ^ 2 ∂μ.toMeasure := by
  rw [Row.pair_self]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (square_integrable μ P Q)
    (.of_forall fun ω => ?_)
  dsimp only
  rw [remainder_apply,one_mul,← hx.2,← hy.2,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  simp only [Law.mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [← sub_mul,abs_mul,Tag.abs_mark,mul_one]
  rfl

variable {I J : Type} [Fintype I] [Fintype J]

theorem weights (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) :
    ∃ W : ℝ, ∀ m d, ∀ i ∈ box m, |Restart.Mask.coefficient m (Tag.menu ψ f) g d i| ≤
      W / (width m:ℝ)^3 := by
  obtain ⟨W,hW⟩ := Stair.weights (Tag.menu ψ f) g
  refine ⟨W,fun m d i hi => le_trans ?_ (hW m d i hi)⟩
  unfold Restart.Mask.coefficient Restart.Mask.weight
  split
  · rw [abs_zero]
    exact abs_nonneg _
  exact le_rfl

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
