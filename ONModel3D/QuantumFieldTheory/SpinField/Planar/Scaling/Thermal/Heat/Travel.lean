module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Cost

/-! The lower side of a plane can be translated away from the upper
side at a cost proportional to the displacement divided by the gap.
The tests may contain different numbers of magnetic insertions. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision MeasureTheory NonGaussian Harmonic
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : State}
    {x : ι → Site} {y : κ → Site} {n : Normal} {d : ℤ} {j : ℕ} {r t A B : ℝ}

theorem travel (h : Mesh.Input ν) (l : ι → Fin 2) (s : κ → Fin 2)
    (ht : 0 < t) (hj : t ≤ 2*j+1) (hx : Scale.Gap x t) (hy : Scale.Gap y t)
    (hp : ∀ i, (d:ℝ) + t ≤ n.ht (x i)) (hn : ∀ i, (n.ht (y i):ℝ) + 2*j + t ≤ d)
    (ha : ∀ u : ι ⊕ ι → Site, Scale.Gap u t → reading ν r (Sum.elim l l) u ≤ A)
    (hb : ∀ u : κ ⊕ κ → Site, Scale.Gap u t → reading ν r (Sum.elim s s) u ≤ B)
    (m : ℕ) :
    |reading ν r (Sum.elim l s) (Sum.elim x y) -
      reading ν r (Sum.elim l s) (Sum.elim x fun i => (-(m:ℤ)) • n.v + y i)| ≤
      (m:ℝ) / t * Real.sqrt (A * B) := by
  let Y := n.mirror (d-j) ∘ y
  have he (i) : (d:ℝ) + t ≤ n.ht (Y i) := by
    simp only [Y, Function.comp_apply, n.ht_mirror]
    push_cast
    linarith only [hn i]
  have hY : Scale.Gap Y t := fun i k hik =>
    (hy i k hik).trans_eq ((n.mirror_isometry (d-j)).dist_eq _ _).symm
  have above {α : Type} (w : α → Site) (hw : ∀ i, (d:ℝ) + t ≤ n.ht (w i)) :
      Word.Above n d w := fun i => by
    exact_mod_cast (le_add_of_nonneg_right ht.le).trans (hw i)
  have hu : n.mirror (d-j) ∘ Y = y := by funext i; exact n.mirror_mirror _ _
  have hv : n.mirror (d-↑(j+m)) ∘ Y = (fun i => (-(m:ℤ)) • n.v + y i) := by
    funext i
    unfold Y
    rw [Function.comp_apply, Function.comp_apply, Normal.mirror_comp,
      show d-↑(j+m)-(d-j) = -(m:ℤ) by omega]
  have hw := shift (j := j) (m := m) h (above x hp) (above Y he)
    (ha _ (Word.diagonal_gap hx hp)) (hb _ (Word.diagonal_gap hY he))
  rw [hu, hv] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) ht hj)
    (Real.sqrt_nonneg _))

theorem cut (ν : State) (r : ℝ) (l : ι → Fin 2) (P : ι → Prop) [DecidablePred P] (x : ι → Site) :
    reading ν r l x = reading ν r
      (Sum.elim (fun i : {a // P a} => l i) (fun i : {a // ¬P a} => l i))
      (Sum.elim (fun i => x i) (fun i => x i)) := by
  unfold reading test
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  symm
  refine Fintype.prod_equiv (Equiv.sumCompl P) _ _ ?_
  rintro (i | i) <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
