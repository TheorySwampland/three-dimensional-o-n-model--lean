module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

/-! A change of unit of the stress tensor multiplies a mixed correlation
by one factor per tensor slot. The magnetic kernel and all magnetic test
units stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter ScalarStressKernel
open scoped Topology

namespace Shear

/-- A single stress factor. The value does not depend on the polarization. -/
def factor (q : ℝ) : Fin 2 ⊕ Tensor → ℝ := Sum.elim (fun _ => 1) (fun _ => q)

def wordScale (q : ℝ) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) : ℝ :=
  ∏ i, factor q (l i)

/-- Change only the stress unit in a separated kernel. -/
def rescale (q : ℝ) (G : ScalarStressKernel 2 (Fin 2)) : ScalarStressKernel 2 (Fin 2) :=
  fun n l x => wordScale q l * G n l x

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

@[simp] theorem factor_transform (q : ℝ) (Q : Tensor) (a : Fin 2 ⊕ Tensor) :
    factor q (transform Q a) = factor q a := by
  cases a <;> rfl

@[simp] theorem wordScale_spin (q : ℝ) (l : Fin n → Fin 2) :
    wordScale q (.inl ∘ l) = 1 := by
  simp [wordScale, factor]

@[simp] theorem wordScale_cons_spin (q : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin 2) :
    wordScale q (Fin.cons (.inl i) l) = wordScale q l := by
  simp [wordScale, factor, Fin.prod_univ_succ]

@[simp] theorem wordScale_cons_tensor (q : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    wordScale q (Fin.cons (.inr A) l) = q * wordScale q l := by
  simp [wordScale, factor, Fin.prod_univ_succ]

theorem wordScale_update (q : ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin n) (A : Tensor) :
    wordScale q (Function.update l i (.inr A)) =
      wordScale q (Function.update l i (.inr 0)) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem wordScale_append (q : ℝ) {m : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    (r : Fin m → Fin 2 ⊕ Tensor) :
    wordScale q (Fin.append l r) = wordScale q l * wordScale q r := by
  simp [wordScale, Fin.prod_univ_add]

@[simp] theorem rescale_spin (q : ℝ) (G : ScalarStressKernel 2 (Fin 2))
    (l : Fin n → Fin 2) (x : Config 2 n) : rescale q G n (.inl ∘ l) x = G n (.inl ∘ l) x := by
  rw [rescale, wordScale_spin, one_mul]

theorem rescale_primary (q : ℝ) (hp : G.IsPrimary (fun _ => Δ)) :
    (rescale q G).IsPrimary (fun _ => Δ) := by
  intro m l x hx
  obtain ⟨hs, hi⟩ := hp m l x hx
  constructor
  · intro Q b r hQ hr
    rw [rescale, hs Q b r hQ hr, rescale]
    simp only [wordScale, Function.comp_apply, factor_transform]
    ring
  · intro hz
    rw [rescale, hi hz, rescale]
    simp only [wordScale, factor_transform]
    ring

theorem rescale_reflection (q : ℝ) (a b : PositiveWord 2 (Fin 2)) :
    reflectedPairing (rescale q G) a b =
      wordScale q a.label * wordScale q b.label * reflectedPairing G a b := by
  rw [reflectedPairing, rescale, wordScale_append, reflectedPairing]
  simp only [wordScale, Function.comp_apply, factor_transform]

theorem rescale_positive (q : ℝ) (hp : G.IsReflectionPositive) :
    (rescale q G).IsReflectionPositive := by
  intro m a c
  convert hp m a (fun i => c i * wordScale q (a i).label) using 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [rescale_reflection]
  ring

private theorem derivative_scale (f : Point 2 → ℝ) (C : ℝ) (u v : Point 2) :
    fderiv ℝ (fun x => C * f x) u v = C * fderiv ℝ f u v := by
  change fderiv ℝ (C • f) u v = _
  rw [fderiv_const_smul_field]
  rfl

theorem rescale_stress (q : ℝ) (ht : G.IsConservedTraceless) :
    (rescale q G).IsConservedTraceless := by
  intro m l x hx i
  obtain ⟨hL, hs, htr, hd⟩ := ht m l x hx i
  have hw (A : Frame 2) : wordScale q (Function.update l i (.inr A)) =
      wordScale q (Function.update l i (.inr 0)) := wordScale_update q l i A
  dsimp only at hL hs htr hd
  simp only [rescale, hw]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A D
    rw [← mul_add]
    exact congrArg (_ * ·) (hL.map_add A D)
  · intro t A
    rw [smul_eq_mul, mul_left_comm t]
    exact congrArg (_ * ·) (hL.map_smul t A)
  · intro A
    exact congrArg (_ * ·) (hs A)
  · exact mul_eq_zero_of_right _ htr
  · intro b
    simp only [derivative_scale, ← Finset.mul_sum, hd b, mul_zero]

theorem rescale_conformal (q : ℝ) (hc : G.IsConformal (fun _ => Δ)) :
    (rescale q G).IsConformal (fun _ => Δ) where
  smooth m l := contDiffOn_const.mul (hc.smooth m l)
  permutation m l x hx π := by
    have he : wordScale q (l ∘ π) = wordScale q l :=
      Equiv.prod_comp π (fun i => factor q (l i))
    rw [rescale, he, hc.permutation m l x hx π, rescale]
  positive := rescale_positive q hc.positive
  primary := rescale_primary q hc.primary
  stress := rescale_stress q hc.stress

/-- The stress unit on a split slot combines with the factors on all
spectators. The identity is exact, also at coincident positions. -/
theorem rescale_splitStress (q : ℝ) (G : ScalarStressKernel 2 (Fin 2))
    (Δ B h : ℝ) (A : Tensor) (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    splitStress (rescale q G) Δ (B / q) h A x l y =
      (q * wordScale q l) * splitStress G Δ B h A x l y := by
  have he : -(3 * Δ) / (8 * Real.pi * (B / q)) = -(3 * Δ) / (8 * Real.pi * B) * q := by
    rw [← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div]
  simp only [splitStress, rescale, he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  erw [wordScale_cons_spin, wordScale_cons_spin]
  ring

theorem rescale_splitting (q : ℝ) (hs : HasPointSplitting G Δ B) :
    HasPointSplitting (rescale q G) Δ (B / q) := by
  intro m l y x hx A hA
  simp only [rescale_splitStress, rescale]
  erw [wordScale_cons_tensor]
  exact (hs m l y x hx A hA).const_mul _

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
