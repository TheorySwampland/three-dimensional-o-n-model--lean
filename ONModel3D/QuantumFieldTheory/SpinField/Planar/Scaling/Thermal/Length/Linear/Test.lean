module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Assembly

/-! The same one-root comparison suffices at both radii. The outer
application uses a full graph. The inner application is made exactly
after a genuine nearest-neighbor entrance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Arrival Critical Filter NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β K U d : ℝ} {N t B L i : ℕ} {z : Site} {a b : ↥(box N)}
  {q : ↥(box N) → ℝ}

theorem first_outside {hb : 0 ≤ β} (ht : 1 ≤ t)
    (he : Entered (freeGraph hb (box N)) 1 (cube z (11*t)) a q) :
    ¬ cube z (10*t) a := by
  intro h
  obtain ⟨v,hv,hjump⟩ := he.adjacent
  apply hv
  have hstep := triangle v.val a.val z
  rw [step_norm hjump] at hstep
  rw [cube,mem_box_norm]
  refine hstep.trans ((add_le_add le_rfl (mem_box_norm.mp h)).trans ?_)
  exact_mod_cast (show 1+10*t ≤ 11*t by omega)

theorem Root.test (hb : β ∈ Set.Ioc 0 betaChi) (h : Root hb.1.le K N L i)
    (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : L+8 ≤ B) (ht : t = B*2^i)
    (hU : price K (11*B) ^ 2 ≤ U)
    (hs : ∀ x ∈ box (110*t), z+x ∈ box N) (ha : ¬ cube z (110*t) a)
    (hb' : ¬ cube z (110*t) b) (hl : Interior hb.1.le d N i t z) :
    Test hb.1.le U d N i t z a b := by
  have h₁ : (L+8)*2^i ≤ t := ht.symm ▸ Nat.mul_le_mul_right _ hB
  have h₂ : 11*t ≤ 11*B*2^i := by rw [ht,mul_assoc]
  have h₃ : 1 ≤ t := by rw [ht]; exact Nat.mul_pos (by omega) (by positivity)
  have h₄ : 1 ≤ 11*B := by omega
  refine ⟨hl,?_,?_⟩
  · intro j r he
    have hq : Clear r z (10*t) :=
      ⟨he.nonnegative,he.decrease,
        fun x hx => hs x (Cut.box_subset (show 10*t ≤ 110*t by omega) hx),
        fun x hx => he.intact x (Cut.box_subset (show 10*t ≤ 11*t by omega) hx)⟩
    have hfar : ¬ cube z (10*t) b :=
      fun h' => hb' (Cut.box_subset (show 10*t ≤ 110*t by omega) h')
    exact (h.product_bound hb hK hL h₄ h₁ (by omega) hq (first_outside h₃ he) hfar).trans
      (mul_le_mul_of_nonneg_right hU (product_nonneg ..))
  · have he : 110*t = 10*(11*t) := by omega
    rw [he] at hs ha hb'
    have hq : Clear (N := N) 1 z (10*(11*t)) := ⟨zero_le_one,le_rfl,hs,fun _ _ => rfl⟩
    exact (h.product_bound hb hK hL h₄ (by omega) h₂ hq ha hb').trans
      (mul_le_mul_of_nonneg_right hU (product_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
