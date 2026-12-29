module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Equate

/-! Cancel the two positive reset factors to recover the annular phase identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

namespace Table

variable (D : Table C A B)

local notation "Z" => C × A × B
local notation "H" => Lp ℂ 2 D.law

private theorem multiply_one :
    multiplier D.law (fun _ => 1) measurable_const
      ⟨1, fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le⟩ = 1 := by
  ext1 x
  apply Lp.ext
  change ⇑(multiplier D.law (fun _ => 1) measurable_const
    ⟨1, fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le⟩ x) =ᵐ[D.law] ⇑x
  simpa only [one_mul] using
    multiplier_ae D.law (fun _ => 1) measurable_const
      ⟨1, fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le⟩ x

theorem phase (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (f : Z → ℂ) (hf : Measurable f) (bf : ∀ z, ‖f z‖ ≤ 1)
    (hc : Commute (multiplier D.law f hf ⟨1,bf⟩ * T *
      (multiplier D.law f hf ⟨1,bf⟩).adjoint) V) :
    ∀ᵐ c ∂D.ρ, ∀ᵐ a ∂D.μ c, ∀ᵐ a' ∂D.μ c, ∀ᵐ b ∂D.ν c, ∀ᵐ b' ∂D.ν c,
      f (c,a,b) * star (f (c,a',b)) = f (c,a,b') * star (f (c,a',b')) := by
  have hsf : Measurable (fun z => star (f z)) := continuous_star.measurable.comp hf
  have bsf : ∀ z, ‖star (f z)‖ ≤ 1 := fun z => (norm_star _).trans_le (bf z)
  have b₁ : ∀ _ : Z, ‖(1 : ℂ)‖ ≤ 1 := fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le
  let P : Pair C A B → Prop := fun z =>
    f (z.1,z.2.1) * star (f (z.1,z.2.2.1,z.2.1.2)) =
      f (z.1,z.2.1.1,z.2.2.2) * star (f (z.1,z.2.2))
  have hm : MeasurableSet {z | P z} := by
    apply measurableSet_eq_fun
    · exact (hf.comp ends_measurable.fst).mul (hsf.comp
        (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.snd)))
    · exact (hf.comp (measurable_fst.prodMk
        (measurable_snd.fst.fst.prodMk measurable_snd.snd.snd))).mul (hsf.comp ends_measurable.snd)
  apply (D.pairs_ae_left (p := P) hm).mp
  have he := D.equate T V hT hV f (fun z => star (f z)) (fun _ => 1)
    (fun _ => 1) f (fun z => star (f z)) hf hsf measurable_const bf bsf b₁
    measurable_const hf hsf b₁ bf bsf
  have he' : multiplier D.law f hf ⟨1,bf⟩ * T *
        multiplier D.law (fun z => star (f z)) hsf ⟨1,bsf⟩ * V * 1 =
      1 * V * multiplier D.law f hf ⟨1,bf⟩ * T *
        multiplier D.law (fun z => star (f z)) hsf ⟨1,bsf⟩ := by
    have hs := hc.eq
    rw [multiplier_adjoint] at hs
    rw [mul_one, one_mul, hs, mul_assoc V, mul_assoc V]
  have hpair := he (by rw [D.multiply_one]; exact he')
  simpa only [P, mul_one, one_mul] using hpair

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
