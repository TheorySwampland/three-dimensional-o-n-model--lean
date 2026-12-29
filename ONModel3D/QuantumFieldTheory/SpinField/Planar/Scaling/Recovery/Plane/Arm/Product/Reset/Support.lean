module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Equate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Slice.Conull
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut

/-! The commuting compressed reset forces a dichotomy of support sections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]

namespace Table

variable (D : Table C A B)

local notation "Z" => C × A × B
local notation "H" => Lp ℂ 2 D.law

theorem corners (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (S : Set Z) (hs : MeasurableSet S) (E : H →L[ℂ] H)
    (h₁ : cut D.law S hs * E = cut D.law S hs * T * cut D.law S hs)
    (h₂ : E * cut D.law S hs = cut D.law S hs * T * cut D.law S hs)
    (hc : Commute E V) :
    ∀ᵐ c ∂D.ρ, ∀ᵐ b ∂D.ν c, ∀ᵐ b' ∂D.ν c, ∀ᵐ a ∂D.μ c, ∀ᵐ a' ∂D.μ c,
      (c,a,b) ∈ S → (c,a',b') ∈ S → ((c,a',b) ∈ S ↔ (c,a,b') ∈ S) := by
  classical
  let P := cut D.law S hs
  let f := S.indicator (fun _ => (1 : ℂ))
  have hf : Measurable f := measurable_const.indicator hs
  have bf (z : Z) : ‖f z‖ ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [f, hz]
  have hP : multiplier D.law f hf ⟨1,bf⟩ = P := rfl
  have hprod : P * T * P * V * P = P * V * P * T * P := by
    calc
      _ = (P * E) * V * P := congrArg (fun x : H →L[ℂ] H => x * V * P) h₁.symm
      _ = (P * V) * (E * P) := by
        simp only [mul_assoc]
        rw [← mul_assoc E V P, hc.eq, mul_assoc V E P]
      _ = _ := by
        simpa only [mul_assoc] using congrArg (fun x : H →L[ℂ] H => P * V * x) h₂
  have hpair := D.equate T V hT hV f f f f f f hf hf hf bf bf bf hf hf hf bf bf bf
    (by rw [hP]; exact hprod)
  let Q (z : Pair C A B) : Prop :=
    f (z.1,z.2.1) * f (z.1,z.2.2.1,z.2.1.2) * f (z.1,z.2.2) =
      f (z.1,z.2.1) * f (z.1,z.2.1.1,z.2.2.2) * f (z.1,z.2.2)
  have hm : MeasurableSet {z | Q z} := by
    apply measurableSet_eq_fun
    · exact ((hf.comp ends_measurable.fst).mul (hf.comp
        (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.snd)))).mul
          (hf.comp ends_measurable.snd)
    · exact ((hf.comp ends_measurable.fst).mul (hf.comp
        (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.snd)))).mul
          (hf.comp ends_measurable.snd)
  filter_upwards [(D.pairs_ae (p := Q) hm).mp hpair] with c hc'
  filter_upwards [hc'] with b hb
  filter_upwards [hb] with b' hb'
  filter_upwards [hb'] with a ha
  filter_upwards [ha] with a' hcorner hleft hright
  by_cases hmid : (c,a',b) ∈ S <;> by_cases hmid' : (c,a,b') ∈ S <;>
    simp [Q, f, hleft, hright, hmid, hmid'] at hcorner ⊢

theorem slices (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (S : Set Z) (hs : MeasurableSet S) (E : H →L[ℂ] H)
    (h₁ : cut D.law S hs * E = cut D.law S hs * T * cut D.law S hs)
    (h₂ : E * cut D.law S hs = cut D.law S hs * T * cut D.law S hs)
    (hc : Commute E V) :
    ∀ᵐ c ∂D.ρ, ∃ good : Set B, (∀ᵐ b ∂D.ν c, b ∈ good) ∧ ∀ b ∈ good, ∀ b' ∈ good,
      (∀ᵐ a ∂D.μ c, (c,a,b) ∈ S ↔ (c,a,b') ∈ S) ∨
      (∀ᵐ a ∂D.μ c, ¬ ((c,a,b) ∈ S ∧ (c,a,b') ∈ S)) := by
  filter_upwards [D.corners T V hT hV S hs E h₁ h₂ hc] with c hc'
  exact Product.slices_conull (S := Prod.mk c ⁻¹' S) (hs.preimage measurable_prodMk_left) hc'

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
