module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! # Sites of a dense record near every point of the layer

A record with few missing sites meets each square of comparable size. The
two sides of the layer can then be treated one after the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {J I : Finset Site} {o x : Site}

theorem missing_anti {r : ℕ} (h : J ⊆ I) : missing I o r ⊆ missing J o r := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h₁,h₂,fun hj => h₃ (h hj)⟩

/-- Projection to the layer. -/
def shadow (x : Site) : Site := ![0,x 1,x 2]

theorem shadow_sub (x : Site) : ‖x - shadow x‖ ≤ |(x 0 : ℝ)| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply,Int.norm_eq_abs,shadow]
  fin_cases i <;> simp

theorem shadow_le (x : Site) : ‖shadow x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := norm_le_pi_norm x i
  fin_cases i
  · simp [shadow]
  · exact h
  exact h

/-- A record with few missing sites meets every planar square of comparable size. -/
theorem meets {n q : ℕ} (h : ((missing J 0 n).card : ℝ) < ((q:ℝ)+1)^2) (hx : ‖x‖ + q ≤ n) :
    ∃ y ∈ J, ‖shadow x - y‖ ≤ q := by
  by_contra! hh
  let f (p : ℕ × ℕ) : Site := ![0,x 1 + p.1,x 2 + p.2]
  have hf : Function.Injective f := by
    intro p p' he
    have h₁ : x 1 + (p.1:ℤ) = x 1 + p'.1 := congrFun he 1
    have h₂ : x 2 + (p.2:ℤ) = x 2 + p'.2 := congrFun he 2
    exact Prod.ext (by omega) (by omega)
  have hd {p : ℕ × ℕ} (hp : p ∈ Finset.range (q+1) ×ˢ Finset.range (q+1)) :
      ‖shadow x - f p‖ ≤ q := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hp
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun i => ?_
    rw [Pi.sub_apply,Int.norm_eq_abs]
    fin_cases i
    · simp [shadow,f]
    · simpa [shadow,f] using Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁)
    simpa [shadow,f] using Nat.lt_succ_iff.mp (Finset.mem_range.mp h₂)
  have hm : (Finset.range (q+1) ×ˢ Finset.range (q+1)).image f ⊆ missing J 0 n := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,rfl,fun hj => (hh _ hj).not_ge (hd hp)⟩
    rw [sub_zero]
    have h₁ := norm_sub_norm_le (f p) (shadow x)
    rw [norm_sub_rev] at h₁
    linarith only [h₁,hd hp,shadow_le x,hx]
  have hc := Finset.card_le_card hm
  rw [Finset.card_image_of_injective _ hf,Finset.card_product,Finset.card_range] at hc
  have hc' : ((q:ℝ)+1)*((q:ℝ)+1) ≤ (missing J 0 n).card := by exact_mod_cast hc
  rw [← sq] at hc'
  exact h.not_ge hc'

/-- The two halves of a panel see a planar set only through the record. -/
theorem halves (hν : IsFreeBoundaryState betaChi ν) {F U A B : Finset Site} {a : ℝ}
    (hJ : J ⊆ F) (hU : U ⊆ F) (hF : Flat F) (hA : ∀ x ∈ A, (0:ℝ) < x 0) (hB : ∀ x ∈ B, (x 0:ℝ) < 0)
    (h₁ : Layer.cmi ν J A F ≤ a) (h₂ : Layer.cmi ν J B F ≤ a) (h₃ : Layer.cmi ν F A B ≤ a) :
    Layer.cmi ν J U (A ∪ B) ≤ 3*a := by
  have flat₀ : ∀ x ∈ F, (x 0:ℝ) = 0 := fun x hx => by rw [hF x hx,Int.cast_zero]
  have hFA : Disjoint F A := Finset.disjoint_left.mpr fun x hx hy => (hA x hy).ne' (flat₀ x hx)
  have hFB : Disjoint F B := Finset.disjoint_left.mpr fun x hx hy => (hB x hy).ne (flat₀ x hx)
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy => (hA x hx).not_gt (hB x hy)
  have h₄ := widen (J := J) hν hU (Finset.Subset.refl (A ∪ B)) (Finset.disjoint_union_right.mpr ⟨hFA,hFB⟩)
  have h₅ := successive ν J A F B
  have h₆ := successive ν J F A B
  rw [Finset.union_comm F A,Finset.union_eq_right.mpr hJ] at h₆
  have h₇ := cmi_nonneg (J := J) hν hAB
  rw [following ν J F A B] at h₄
  rw [swap] at h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
