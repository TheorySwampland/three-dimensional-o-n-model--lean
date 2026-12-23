module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Killed

/-! Kernels killed at a measurable rate are determined by the two mark identities with the free kernel. The resolvent identity, uniqueness and symmetry follow by cancelling finite terms off the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U : Space → ℝ≥0∞} {w W : Space → ℝ≥0∞} {A B C : Space → Space → ℝ≥0∞} {x y z : Space}

/-- The kernel of the potential killed at rate w. -/
structure Killed (U w : Space → ℝ≥0∞) (A : Space → Space → ℝ≥0∞) : Prop where
  measurable : Measurable (Function.uncurry A)
  diagonal : ∀ x, A x x = ∞
  right : ∀ x y, A x y + comp w A (free U) x y = U (x-y)
  left : ∀ x y, A x y + comp w (free U) A x y = U (x-y)

theorem Green.free_measurable (h : Green U) : Measurable (Function.uncurry (free U)) :=
  h.continuous.measurable.comp (measurable_fst.sub measurable_snd)

theorem left_section (hA : Measurable (Function.uncurry A)) (x : Space) : Measurable (A x) :=
  hA.of_uncurry_left

theorem right_section (hA : Measurable (Function.uncurry A)) (y : Space) :
    Measurable fun x => A x y := hA.of_uncurry_right

theorem link_measurable (hw : Measurable w) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) (x y : Space) :
    Measurable fun z => A x z * w z * B z y :=
  ((left_section hA x).mul hw).mul (right_section hB y)

theorem comp_mono {D : Space → Space → ℝ≥0∞} (hw : ∀ z, w z ≤ W z) (hA : ∀ z, A x z ≤ B x z)
    (hC : ∀ z, C z y ≤ D z y) : comp w A C x y ≤ comp W B D x y :=
  lintegral_mono fun z => mul_le_mul' (mul_le_mul' (hA z) (hw z)) (hC z)

theorem comp_measurable (hw : Measurable w) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) : Measurable (Function.uncurry (comp w A B)) := by
  refine Measurable.lintegral_prod_right' (f := fun p : (Space × Space) × Space =>
    A p.1.1 p.2 * w p.2 * B p.2 p.1.2) ?_
  exact ((hA.comp (measurable_fst.fst.prodMk measurable_snd)).mul (hw.comp measurable_snd)).mul
    (hB.comp (measurable_snd.prodMk measurable_fst.snd))

/-- Compositions through two potentials are associative. -/
theorem comp_assoc (hw : Measurable w) (hW : Measurable W) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) (hC : Measurable (Function.uncurry C)) (x y : Space) :
    comp W (comp w A B) C x y = comp w A (comp W B C) x y := by
  have h₁ (z : Space) : comp w A B x z * W z * C z y =
      ∫⁻ t, A x t * w t * B t z * (W z * C z y) := by
    rw [lintegral_mul_const _ (link_measurable hw hA hB x z),mul_assoc]
    rfl
  have h₂ (t : Space) : A x t * w t * comp W B C t y =
      ∫⁻ z, A x t * w t * (B t z * W z * C z y) :=
    (lintegral_const_mul _ (link_measurable hW hB hC t y)).symm
  unfold comp at h₁ h₂ ⊢
  simp_rw [h₁,h₂]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun t => lintegral_congr fun z => by ring
  · refine Measurable.aemeasurable ?_
    exact ((((left_section hA x).comp measurable_snd).mul (hw.comp measurable_snd)).mul
      (hB.comp (measurable_snd.prodMk measurable_fst))).mul
        ((hW.comp measurable_fst).mul ((right_section hC y).comp measurable_fst))

theorem comp_add_left (hw : Measurable w) (hA : Measurable (Function.uncurry A))
    (hC : Measurable (Function.uncurry C)) (x y : Space) :
    comp w (fun x y => A x y + B x y) C x y = comp w A C x y + comp w B C x y := by
  unfold comp
  simp_rw [add_mul]
  exact lintegral_add_left (link_measurable hw hA hC x y) _

theorem comp_add_right (hw : Measurable w) (hA : Measurable (Function.uncurry A))
    (hC : Measurable (Function.uncurry C)) (x y : Space) :
    comp w C (fun x y => A x y + B x y) x y = comp w C A x y + comp w C B x y := by
  unfold comp
  simp_rw [mul_add]
  exact lintegral_add_left (link_measurable hw hC hA x y) _

theorem comp_split (hw : Measurable w) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) (hle : ∀ z, w z ≤ W z) (x y : Space) :
    comp W A B x y = comp (fun z => W z - w z) A B x y + comp w A B x y := by
  unfold comp
  rw [← lintegral_add_right _ (link_measurable hw hA hB x y)]
  exact lintegral_congr fun z => by rw [← add_mul,← mul_add,tsub_add_cancel_of_le (hle z)]

namespace Killed
variable (h : Green U)

theorem le (hA : Killed U w A) (x y : Space) : A x y ≤ U (x-y) :=
  le_self_add.trans_eq (hA.right x y)

include h in
/-- The resolvent identity for two rates. -/
theorem resolvent (hA : Killed U w A) (hB : Killed U W B) (hw : Measurable w) (hW : Measurable W)
    (hle : ∀ z, w z ≤ W z) (x y : Space) :
    A x y = B x y + comp (fun z => W z - w z) B A x y := by
  rcases eq_or_ne x y with rfl|hn
  · rw [hA.diagonal,hB.diagonal,top_add]
  have hf := h.finite _ (sub_ne_zero.mpr hn)
  let X := comp w B A x y
  let Q := comp W B (comp w (free U) A) x y
  have hu := h.free_measurable
  have hX : X ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (le_trans ?_ (le_add_self.trans_eq (hA.left x y)))
    exact lintegral_mono fun z => mul_le_mul_left (mul_le_mul_left (hB.le x z) _) _
  have hQ : Q ≠ ∞ := by
    refine ne_top_of_le_ne_top hf (le_trans ?_ (le_add_self.trans_eq (hB.right x y)))
    exact lintegral_mono fun z => mul_le_mul_right (le_add_self.trans_eq (hA.left z y)) _
  have h₁ : comp W B (free U) x y = comp W B A x y + Q := by
    rw [← comp_add_right hW hA.measurable hB.measurable]
    exact lintegral_congr fun z => congrArg (_ * ·) (hA.left z y).symm
  have h₂ : comp w (free U) A x y = X + Q := by
    have he : comp w (free U) A x y =
        comp w (fun x y => B x y + comp W B (free U) x y) A x y :=
      lintegral_congr fun z => congrArg (· * w z * A z y) (hB.right x z).symm
    rw [he,comp_add_left hw hB.measurable hA.measurable,
      comp_assoc hW hw hB.measurable hu hA.measurable]
  have he : (A x y + X) + Q = (B x y + comp (fun z => W z - w z) B A x y + X) + Q := by
    rw [add_assoc,← h₂,hA.left x y,add_assoc (B x y),
      ← comp_split hw hB.measurable hA.measurable hle,add_assoc,← h₁,hB.right x y]
  exact (ENNReal.add_left_inj hX).mp ((ENNReal.add_left_inj hQ).mp he)

include h in
theorem unique (hA : Killed U w A) (hB : Killed U w B) (hw : Measurable w) : A = B := by
  funext x y
  rw [hA.resolvent h hB hw hw (fun _ => le_rfl)]
  simp [comp]

include h in
theorem antitone (hA : Killed U w A) (hB : Killed U W B) (hw : Measurable w) (hW : Measurable W)
    (hle : ∀ z, w z ≤ W z) (x y : Space) : B x y ≤ A x y :=
  le_self_add.trans_eq (hA.resolvent h hB hw hW hle x y).symm

include h in
theorem symmetric (hA : Killed U w A) (hw : Measurable w) (x y : Space) : A x y = A y x := by
  have hf : Killed U w fun x y => A y x := by
    refine ⟨hA.measurable.comp measurable_swap,hA.diagonal,fun x y => ?_,fun x y => ?_⟩
    · rw [h.swap x y,← hA.left y x]
      congr 1
      refine lintegral_congr fun z => ?_
      rw [free,free,h.swap z y]
      ring
    · rw [h.swap x y,← hA.right y x]
      congr 1
      refine lintegral_congr fun z => ?_
      rw [free,free,h.swap x z]
      ring
  exact congrFun (congrFun (hA.unique h hf hw) x) y

end Killed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
