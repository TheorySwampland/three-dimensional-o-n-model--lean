module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Action.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Compose

/-! Equality of two physical products is tested on all pairs of records. -/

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

theorem equate (T V : H →L[ℂ] H) (hT : D.Acts T D.left) (hV : D.Acts V D.right)
    (f g h f' g' h' : Z → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (hf' : Measurable f') (hg' : Measurable g') (hh' : Measurable h')
    (bf' : ∀ z, ‖f' z‖ ≤ 1) (bg' : ∀ z, ‖g' z‖ ≤ 1) (bh' : ∀ z, ‖h' z‖ ≤ 1)
    (he : multiplier D.law f hf ⟨1,bf⟩ * T * multiplier D.law g hg ⟨1,bg⟩ * V *
        multiplier D.law h hh ⟨1,bh⟩ =
      multiplier D.law f' hf' ⟨1,bf'⟩ * V * multiplier D.law g' hg' ⟨1,bg'⟩ * T *
        multiplier D.law h' hh' ⟨1,bh'⟩) :
    ∀ᵐ z ∂D.pairs,
      f (z.1,z.2.1) * g (z.1,z.2.2.1,z.2.1.2) * h (z.1,z.2.2) =
        f' (z.1,z.2.1) * g' (z.1,z.2.1.1,z.2.2.2) * h' (z.1,z.2.2) := by
  let L (z : Pair C A B) := f (z.1,z.2.1) * g (z.1,z.2.2.1,z.2.1.2) * h (z.1,z.2.2)
  let R (z : Pair C A B) := f' (z.1,z.2.1) * g' (z.1,z.2.1.1,z.2.2.2) * h' (z.1,z.2.2)
  have h₁ : Measurable (fun z : Pair C A B => (z.1,z.2.2.1,z.2.1.2)) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.snd)
  have h₂ : Measurable (fun z : Pair C A B => (z.1,z.2.1.1,z.2.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.snd)
  refine D.compare (f := L) (g := R)
    (((hf.comp ends_measurable.fst).mul (hg.comp h₁)).mul (hh.comp ends_measurable.snd))
    (((hf'.comp ends_measurable.fst).mul (hg'.comp h₂)).mul (hh'.comp ends_measurable.snd))
    (fun _ => unit_mul (unit_mul (bf _) (bg _)) (bh _))
    (fun _ => unit_mul (unit_mul (bf' _) (bg' _)) (bh' _)) ?_
  intro u v hu hv
  have hl := (D.compose_left f g h hf hg hh bf bg bh u v hu hv).symm.trans
    (D.left_integral T V hT hV f g h hf hg hh bf bg bh u v hu hv)
  have hr := (D.compose_right f' g' h' hf' hg' hh' bf' bg' bh' u v hu hv).symm.trans
    (D.right_integral T V hT hV f' g' h' hf' hg' hh' bf' bg' bh' u v hu hv)
  rw [he] at hl
  simpa only [L, R, mul_assoc] using hl.trans hr.symm

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
