module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Joint
import Mathlib.Tactic.Linarith

/-! Locality is pointwise, including null field samples. All private
input masses in the joint root table are read from the enlarged core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical Recovery.Smooth.Exterior StatisticalMechanics
open Sensor (D)
open Planar.Recovery.Strong.Magnetic (info)

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

variable {μ : FieldLaw 2} {W : Reader A} {a u Δ : ℝ}

theorem fits (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (i : ↥(box r)) (hroot : ∃ j ∈ J.cell, j ∈ move i.val (box n)) (d : ↥(region J n i.val)) :
    ‖d.val‖ + 1/2 ≤ (width r:ℝ)*u := by
  have h := mul_lt_mul_of_pos_left hn.2.1 (show (0:ℝ) < width r by exact_mod_cast width_pos _)
  rw [mul_add,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (width_pos r).ne')] at h
  rcases mem_union.mp d.property with hd|hd
  · rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at hd
    obtain ⟨j,hj,hm⟩ := hroot
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,norm_sub_rev] at hm
    have he := (norm_le_norm_sub_add d.val i.val).trans (add_le_add hd
      ((norm_le_norm_sub_add i.val j).trans (add_le_add hm le_rfl)))
    linarith only [h,he,hi j hj]
  exact (hi _ hd).trans (by linarith only [h,Nat.cast_nonneg (α := ℝ) n])



def fine (W : Reader A) (Δ : ℝ) (r : ℕ) (ω : Field 2) :=
  W.sensor.read (D Δ r ω)

theorem mean_eq (W : Reader A) (Δ : ℝ) (r : ℕ) (i : Site)
    (f : (↥(box n) → A) → ℝ) (ω : Field 2) :
    mean W n f (child Δ r ω i) =
      (Law.array (fun j : ↥(box n) => fine W Δ r ω (i + j.val))).mean f := by
  rw [mean,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm]
  unfold probability
  refine congrArg (fun t : ℝ => t * f x) (prod_congr rfl fun j _ => ?_)
  have h : (Reference.translate i).comp (Reference.translate j.val) =
      Reference.translate (i+j.val) := (Reference.translate_add ..).symm
  change (W.law ((D Δ r ω).comp ((Reference.translate i).comp
    (Reference.translate j.val)))).mass _ = _
  rw [h]
  rfl

private theorem vanishing [Nonempty A] (J : Channel (width r) A) (i : Site)
    (h : ¬ ∃ j ∈ J.cell, j ∈ move i (box n)) (P : Site → Law A)
    (f : (↥(box n) → A) → ℝ) (b : A) : center J P i f b = 0 := by
  let Q := fun j : ↥(region J n i) => P j.val
  have hf (y z : ↥(region J n i) → A)
      (he : ∀ j ∉ Set.range (root J n i), y j = z j) :
      f (y ∘ slot J n i) = f (z ∘ slot J n i) := by
    apply congrArg f
    funext j
    refine he _ ?_
    rintro ⟨w,hw⟩
    have hz : w.val = i + j.val := congrArg Subtype.val hw
    exact h ⟨w.val,w.property,hz.symm ▸ (mem_move _ _).mpr j.property⟩
  have he := factor Q (root J n i) (fun y => f (y ∘ slot J n i)) (fun x => (J.rule x).mass b) hf
  rw [marginal Q (slot J n i) f] at he
  rw [center,sub_eq_zero]
  unfold chances
  simp only [smul_zero,zero_add]
  exact he

theorem field_measurable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hw : Realizes μ Δ J q W a)
    (hi : ∀ j ∈ J.cell, ‖j‖ + 1/2 ≤ (width r:ℝ)*a)
    (hn : 0 < a ∧ a + 2*((n:ℝ)+1)/(width r:ℝ) < u ∧ u < 1/2)
    (i : ↥(box r)) (f : (↥(box n) → A) → ℝ) (b : A) :
    Measurable[information (core u)] (fun ω => center J (fine W Δ r ω) i.val f b) := by
  let _ : MeasurableSpace (Field 2) := information (core u)
  by_cases hroot : ∃ j ∈ J.cell, j ∈ move i.val (box n)
  case neg =>
    simp_rw [vanishing J i.val hroot]
    exact measurable_const
  have hm (j : ↥(region J n i.val)) (z : A) :
      Measurable (fun ω => (fine W Δ r ω j.val).mass z) :=
    placed (hw.inside.tight hw.narrow.le) Δ j.val (fits hi hn i hroot j) z
  have hb (j : ↥J.cell) (z : A) :
      Measurable (fun ω => (fine W Δ r ω (width r • (0:Site) + j.val)).mass z) := by
    rw [smul_zero,zero_add]
    exact hm (root J n i.val j) z
  refine Measurable.sub ?_ (Measurable.mul ?_ ?_)
  · exact Finset.measurable_sum _ fun y _ =>
      (Finset.measurable_prod _ fun j _ => hm j (y j)).mul_const _
  · exact Finset.measurable_sum _ fun y _ =>
      (Finset.measurable_prod _ fun j _ => hm (slot J n i.val j) (y j)).mul_const _
  exact Finset.measurable_sum _ fun y _ =>
    (Finset.measurable_prod _ fun j _ => hb j (y j)).mul_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
