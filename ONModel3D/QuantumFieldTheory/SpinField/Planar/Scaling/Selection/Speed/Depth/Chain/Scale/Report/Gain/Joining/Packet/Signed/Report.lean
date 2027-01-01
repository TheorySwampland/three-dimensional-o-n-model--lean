module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Pull

/-! Average event reports without extending the internal symmetries of the moving law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Reference Meet MeasureTheory Filter Stress
open Meet.Restart.Tagged
open Meet.Restart.Tagged.Omit (transform)
open Meet.Reading
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {φ : Group3 →* Equiv.Perm A} {W : Reader A}
    {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : Letters A} {F : Hilbert q}

theorem Report.signed_average_hilbert (hr : Report μ W F H V)
    (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure) :
    Report μ W ((Fintype.card Group3:ℝ)⁻¹ • ∑ g, U.operator g F)
      (fun ω => (Fintype.card Group3:ℝ)⁻¹ * ∑ g, H (transform g ω)) (Symmetry.average φ V) := by
  intro S hS x
  let Y (g : Group3) (ω : Field 2) :=
    H (transform g ω) * probability W S x ω + inserted W (Symmetry.pull φ g V) S hS x ω
  have hi (g : Group3) : Integrable (Y g) μ.toMeasure := by
    have hm := ho.transform_ae hμ g
    exact Symmetry.entry (V := Symmetry.pull φ g V) W (hm.integrable_comp_of_integrable hH)
      (fun b => hm.integrable_comp_of_integrable (hV ((φ g).symm b))) S hS x
  have he (g : Group3) : ⟪(Hilbert.tests q).word S x,U.operator g F⟫ =
      ∫ ω, Y g ω ∂μ.toMeasure :=
    hr.signed_pull U hs hl hμ ho hw hH hV g S hS x
  rw [real_inner_smul_right,inner_sum]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun g _ => hi g),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Y,inserted,Symmetry.average,Finset.sum_add_distrib,← Finset.sum_mul,mul_add,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
