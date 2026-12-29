module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Compose.Integral
import Mathlib.Tactic.Ring

/-! The two orders of reset composition have the same positive rectangle weight. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table

open MeasureTheory Set
open scoped Classical

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (D : Table C A B)

private theorem compose_left_raw (f g h : C × A × B → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    (∫ z, f z * D.left (fun w => g w * D.right h w) z ∂D.law) =
      ∫ z, D.weight z * f (z.1,z.2.1) * g (z.1,z.2.2.1,z.2.1.2) * h (z.1,z.2.2) ∂D.pairs := by
  let F (z : C × A × B) := f z * D.left (fun w => g w * D.right h w) z
  let G (z : Pair C A B) := D.weight z * f (z.1,z.2.1) *
    g (z.1,z.2.2.1,z.2.1.2) * h (z.1,z.2.2)
  have hF : Measurable F := hf.mul (D.left_measurable (hg.mul (D.right_measurable hh)))
  have hG : Measurable G := ((D.weight_measurable.mul (hf.comp (by fun_prop))).mul
    (hg.comp (by fun_prop))).mul (hh.comp (by fun_prop))
  have bG (z : Pair C A B) : ‖G z‖ ≤ 1 :=
    unit_mul (unit_mul (unit_mul (D.weight_le z) (bf _)) (bg _)) (bh _)
  refine D.integral_compare hF hG
    (fun z => unit_mul (bf z) (D.left_le (fun w => unit_mul (bg w) (D.right_le bh w)) z)) bG ?_
  intro c p
  change F (c,p) = ∫ q, G (c,p,q) ∂(D.μ c).prod (D.ν c)
  rw [integral_prod (fun q : A × B => G (c,p,q))
    (integrable_unit ((D.μ c).prod (D.ν c)) (hG.comp (by fun_prop)) (fun q => bG (c,p,q)))]
  simp only [F, G, left, right, weight, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun a => integral_congr_ae (.of_forall fun b => ?_))
  ring

private theorem compose_right_raw (f g h : C × A × B → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1) :
    (∫ z, f z * D.right (fun w => g w * D.left h w) z ∂D.law) =
      ∫ z, D.weight z * f (z.1,z.2.1) * g (z.1,z.2.1.1,z.2.2.2) * h (z.1,z.2.2) ∂D.pairs := by
  let F (z : C × A × B) := f z * D.right (fun w => g w * D.left h w) z
  let G (z : Pair C A B) := D.weight z * f (z.1,z.2.1) *
    g (z.1,z.2.1.1,z.2.2.2) * h (z.1,z.2.2)
  have hF : Measurable F := hf.mul (D.right_measurable (hg.mul (D.left_measurable hh)))
  have hG : Measurable G := ((D.weight_measurable.mul (hf.comp (by fun_prop))).mul
    (hg.comp (by fun_prop))).mul (hh.comp (by fun_prop))
  have bG (z : Pair C A B) : ‖G z‖ ≤ 1 :=
    unit_mul (unit_mul (unit_mul (D.weight_le z) (bf _)) (bg _)) (bh _)
  refine D.integral_compare hF hG
    (fun z => unit_mul (bf z) (D.right_le (fun w => unit_mul (bg w) (D.left_le bh w)) z)) bG ?_
  intro c p
  change F (c,p) = ∫ q, G (c,p,q) ∂(D.μ c).prod (D.ν c)
  rw [integral_prod_symm (fun q : A × B => G (c,p,q))
    (integrable_unit ((D.μ c).prod (D.ν c)) (hG.comp (by fun_prop)) (fun q => bG (c,p,q)))]
  simp only [F, G, left, right, weight, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun b => integral_congr_ae (.of_forall fun a => ?_))
  ring

private theorem cut_source (u : Set (C × A × B)) (hu : MeasurableSet u)
    (f G : C × A × B → ℂ) :
    (∫ z in u, f z * G z ∂D.law) = ∫ z, u.indicator f z * G z ∂D.law := by
  rw [← integral_indicator hu]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ u <;> simp [hz]

private theorem cut_target (u v : Set (C × A × B)) (hu : MeasurableSet u) (hv : MeasurableSet v)
    (f h : C × A × B → ℂ) (g : Pair C A B → ℂ) :
    (∫ z, D.weight z * u.indicator f (z.1,z.2.1) * g z * v.indicator h (z.1,z.2.2) ∂D.pairs) =
      ∫ z in rect u v, D.weight z * f (z.1,z.2.1) * g z * h (z.1,z.2.2) ∂D.pairs := by
  have he : Measurable (ends (C := C) (A := A) (B := B)) := by
    unfold ends
    fun_prop
  have hm : MeasurableSet (rect u v) := (hu.prod hv).preimage he
  rw [← integral_indicator hm]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases h₁ : (z.1,z.2.1) ∈ u <;> by_cases h₂ : (z.1,z.2.2) ∈ v <;>
    simp [rect, ends, h₁, h₂]

/-- Testing the left-after-right reset on a rectangle gives its integral over the paired law. -/
theorem compose_left (f g h : C × A × B → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (u v : Set (C × A × B)) (hu : MeasurableSet u) (hv : MeasurableSet v) :
    (∫ z in u, f z * D.left (fun w => g w * D.right (v.indicator h) w) z ∂D.law) =
      ∫ z in rect u v, D.weight z * f (z.1,z.2.1) * g (z.1,z.2.2.1,z.2.1.2) *
        h (z.1,z.2.2) ∂D.pairs := by
  rw [cut_source D u hu]
  exact (compose_left_raw D (u.indicator f) g (v.indicator h) (hf.indicator hu) hg
    (hh.indicator hv) (fun z => (norm_indicator_le_norm_self f z).trans (bf z))
      bg (fun z => (norm_indicator_le_norm_self h z).trans (bh z))).trans
    (cut_target D u v hu hv f h fun z => g (z.1,z.2.2.1,z.2.1.2))

/-- Testing the right-after-left reset gives the other intermediate corner. -/
theorem compose_right (f g h : C × A × B → ℂ)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (bf : ∀ z, ‖f z‖ ≤ 1) (bg : ∀ z, ‖g z‖ ≤ 1) (bh : ∀ z, ‖h z‖ ≤ 1)
    (u v : Set (C × A × B)) (hu : MeasurableSet u) (hv : MeasurableSet v) :
    (∫ z in u, f z * D.right (fun w => g w * D.left (v.indicator h) w) z ∂D.law) =
      ∫ z in rect u v, D.weight z * f (z.1,z.2.1) * g (z.1,z.2.1.1,z.2.2.2) *
        h (z.1,z.2.2) ∂D.pairs := by
  rw [cut_source D u hu]
  exact (compose_right_raw D (u.indicator f) g (v.indicator h) (hf.indicator hu) hg
    (hh.indicator hv) (fun z => (norm_indicator_le_norm_self f z).trans (bf z))
      bg (fun z => (norm_indicator_le_norm_self h z).trans (bh z))).trans
    (cut_target D u v hu hv f h fun z => g (z.1,z.2.1.1,z.2.2.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table
end
