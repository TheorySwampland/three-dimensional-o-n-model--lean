module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Entry

/-! The same Reynolds projection applies to the observed
letters and to the two terms of the field representation. The
identity holds on every finite event containing the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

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

theorem Report.average_hilbert (hr : Report μ W F H V)
    (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure) :
    Report μ W ((Fintype.card Group3:ℝ)⁻¹ • ∑ g, U.operator g F)
      (fun ω => (Fintype.card Group3:ℝ)⁻¹ * ∑ g, H (transform g ω)) (Symmetry.average φ V) := by
  intro S hS x
  let Y (g : Group3) (ω : Field 2) :=
    H (transform g ω) * probability W S x ω + inserted W (Symmetry.pull φ g V) S hS x ω
  have hi (g : Group3) : Integrable (Y g) μ.toMeasure := by
    have hm := transform_ae hμ ho g
    exact Symmetry.entry (V := Symmetry.pull φ g V) W (hm.integrable_comp_of_integrable hH)
      (fun b => hm.integrable_comp_of_integrable (hV ((φ g).symm b))) S hS x
  have he (g : Group3) : ⟪(Hilbert.tests q).word S x,U.operator g F⟫ =
      ∫ ω, Y g ω ∂μ.toMeasure :=
    hr.pull U hs hl hμ ho hw hH hV g S hS x
  rw [real_inner_smul_right,inner_sum]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun g _ => hi g),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Y,inserted,Symmetry.average,Finset.sum_add_distrib,← Finset.sum_mul,mul_add,mul_assoc]

variable [Nonempty A] {hk : K.push q = q}

theorem Report.average {f : LocalTest.regular hk} (hr : Report μ W f.val H V)
    (U : Restart.Layer.Cubic Group3 K q)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure) :
    Report μ W (U.reynolds hk f).val
      (fun ω => (Fintype.card Group3:ℝ)⁻¹ * ∑ g, H (transform g ω)) (Symmetry.average φ V) := by
  rw [U.reynolds_apply,Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact hr.average_hilbert U hs hl hμ ho hw hH hV

theorem Report.invariant (U : Restart.Layer.Cubic Group3 K q) (x : U.Sym hk)
    (hr : Report μ W (U.I hk x).val H V)
    (hs : ∀ g, U.site g = site g.1) (hl : ∀ g, U.letter g = φ g)
    (hμ : ConformalLaw μ Δ) (ho : Critical.Interaction.OrthogonalLaw μ) (hw : Symmetry.Almost φ μ W)
    (hH : Integrable H μ.toMeasure) (hV : ∀ b, Integrable (fun ω => V ω b) μ.toMeasure) :
    Report μ W (U.I hk x).val
      (fun ω => (Fintype.card Group3:ℝ)⁻¹ * ∑ g, H (transform g ω)) (Symmetry.average φ V) := by
  have h := hr.average U hs hl hμ ho hw hH hV
  rwa [U.reynolds_fixed hk _ (fun g => U.invariant hk g x)] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
