module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Cyclic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier

/-! Local approximation of bounded real readings recovers the magnetic space from the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal


open Critical MeasureTheory Set
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Scaling.Recovery.Plane.Arm
open Sheet (multiplier)
open Recovery.Plane.Embedding (realVector)

variable {μ : FieldLaw 2} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]

theorem distance (μ : FieldLaw 2) {f g : Field 2 → ℝ}
    (hf : Measurable[zeroRecord] f) (bf : ∀ φ, |f φ| ≤ 1)
    (hg : Measurable[zeroRecord] g) (bg : ∀ φ, |g φ| ≤ 1) :
    dist (multiplier μ f hf bf (vacuum μ)) (multiplier μ g hg bg (vacuum μ)) =
      lpNorm (f-g) 2 μ.toMeasure := by
  rw [dist_eq_norm]
  change ‖(multiplier μ f hf bf (vacuum μ)).val - (multiplier μ g hg bg (vacuum μ)).val‖ = _
  rw [Sheet.multiplier_apply,Sheet.multiplier_apply,Lp.norm_def,← toReal_eLpNorm]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    ((hf.mono zeroRecord_le le_rfl).sub (hg.mono zeroRecord_le le_rfl)).aestronglyMeasurable
  filter_upwards [Lp.coeFn_sub (Sheet.mul μ.toMeasure f (hf.mono zeroRecord_le le_rfl) bf (vacuum μ).val)
    (Sheet.mul μ.toMeasure g (hg.mono zeroRecord_le le_rfl) bg (vacuum μ).val),
    Sheet.mul_ae _ f (hf.mono zeroRecord_le le_rfl) bf (vacuum μ).val,
    Sheet.mul_ae _ g (hg.mono zeroRecord_le le_rfl) bg (vacuum μ).val,
    vacuum_ae μ] with ω hs h₁ h₂ hv
  rw [hs,Pi.sub_apply,h₁,h₂,hv,mul_one,mul_one,← Complex.ofReal_sub,Complex.norm_real]
  rfl

theorem reach {Ω : H} (D : VonNeumannAlgebra H) (j : space μ →ₗᵢ[ℂ] H)
    (h : ∀ (f : Field 2 → ℝ), Measurable[zeroRecord] f → (∀ φ, |f φ| ≤ 1) →
      ∀ ε > (0 : ℝ), ∃ (g : Field 2 → ℝ) (hg : Measurable[zeroRecord] g)
        (bg : ∀ φ, |g φ| ≤ 1) (A : D),
        lpNorm (f-g) 2 μ.toMeasure < ε ∧ A.val Ω = j (multiplier μ g hg bg (vacuum μ))) :
    range j ⊆ closure (range fun A : D => A.val Ω) := by
  let K := Cyclic.space D Ω
  let Q := K.toSubmodule.starProjection
  rintro _ ⟨x,rfl⟩
  refine (Cyclic.mem_space D Ω _).mp (K.toSubmodule.starProjection_eq_self_iff.mp ?_)
  refine Action.ext_unit (Q.comp j.toContinuousLinearMap) j.toContinuousLinearMap ?_ x
  intro u hu hb
  change Q (j (realVector u hu)) = j (realVector u hu)
  apply K.toSubmodule.starProjection_eq_self_iff.mpr
  apply (Cyclic.mem_space D Ω _).mpr
  obtain ⟨f,hf,bf,he⟩ := Sheet.exists_bounded_representative μ u hu hb
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨g,hg,bg,A,hd,hA⟩ := h f hf bf ε hε
  refine ⟨A.val Ω,⟨A,rfl⟩,?_⟩
  rw [hA,j.isometry.dist_eq,← Sheet.multiplier_vacuum μ f hf bf u hu he,distance]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
