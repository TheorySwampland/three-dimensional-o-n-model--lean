module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Pair

/-! Two independent public tables yield the inner product of the continuum
tensor entries after integrating the centered readings over the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Reconstructs Scales)
open QFTInfra.Field.CorrelationFunction
open scoped InnerProductSpace
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law

open Stress.Fixed.Construction.Mesh
variable {μ : FieldLaw 2}

theorem continuum_inner {I : Type} [Fintype I] (U : Bool → Table I) (M : ℝ)
    (w : Bool → Weight I)
    (he : ∀ b, ∀ᵐ ω ∂μ.toMeasure, reading μ (U b) M (w b) ω =
      (U b).rootRead μ M (w b) ω - ∫ τ, (U b).rootRead μ M (w b) τ ∂μ.toMeasure) :
    continuum μ U M w = ⟪reading μ (U false) M (w false),reading μ (U true) M (w true)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he false,he true] with ω h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

theorem tensor_inner (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ))
    {M Δ : ℝ} {N : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    (a : Spacing) (hM : 1 ≤ M) (hm : FirstZero.RegularLaw μ) (hw : Reconstructs μ N J)
    (hd : Scales μ Δ) (x y : Point 2) (i j l m : Fin 3) :
    let F := tensor μ W H k hk M Δ a
    let D := Sensor.table W H k hk M Δ a
    ⟪F x i j,F y l m⟫_ℝ = Sensor.intensity k a ^ 2 * ∫ t, ∫ u,
      continuum μ (fun b => if b then D y u else D x t) M
        (fun b => if b then affine (D y) (Grid.entry l m) u else affine (D x) (Grid.entry i j) t)
          ∂(Grid.Net.law H).toMeasure ∂(Grid.Net.law H).toMeasure := by
  intro F D
  obtain ⟨_,hx⟩ := (Sensor.design W H k hk a x hM hm hw hd).affine_plan (Grid.entry i j)
  obtain ⟨_,hy⟩ := (Sensor.design W H k hk a y hM hm hw hd).affine_plan (Grid.entry l m)
  dsimp only [F,tensor,affinePlan]
  rw [hx.inner_plan hm]
  conv_rhs => rw [sq,mul_assoc,← integral_const_mul]
  refine congrArg (Sensor.intensity k a * ·) (integral_congr_ae (ae_of_all _ fun t => ?_))
  dsimp only
  rw [real_inner_comm,hy.inner_plan hm]
  refine congrArg (Sensor.intensity k a * ·) (integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [real_inner_comm]
  symm
  apply continuum_inner
  intro b
  cases b
  · exact hx.reading_ae hm t
  · exact hy.reading_ae hm u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public
end
