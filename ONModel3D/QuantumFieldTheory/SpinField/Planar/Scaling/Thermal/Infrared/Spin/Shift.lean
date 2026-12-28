module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin.Derivative

/-! The lowering step splits a real Fourier pair into the frequencies
l−1, l and l+1 without choosing an angular basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open QFTInfra.CFT QFTInfra.Foundation Filter Stress Stress.Insertion.Radial
open Stress.Insertion
open StressTensor.Unitarity
open scoped Topology InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p t l : ℝ} {i j : Fin 3}
    {x y : Space G Δ}
    {a b : Fin 3 → Space G Δ}

theorem Speed.lower₀ (h : Speed x (l • y)) (hc : G.IsConformal (fun _ => Δ))
    (ha : ∀ i, Lowers i x (a i)) (hb : ∀ i, Lowers i y (b i)) (w : Word) :
    ⟪a 0,Word.M G Δ 0 1 w⟫_ℝ =
      l * ⟪b 0,vector G Δ w⟫_ℝ + ⟪a 1,vector G Δ w⟫_ℝ := by
  have hi : Radial.angular (translation w.length 0) 0 1 = -translation w.length 1 := by
    funext k
    simp [Radial.angular,translation,axis]
  have hh := h.lower hc (ha 0) w.label w.good
  rw [hi,map_neg,inner_neg_right,sub_neg_eq_add,real_inner_smul_left] at hh
  rw [(hb 0).vector,(ha 1).vector]
  exact hh

theorem Speed.lower₁ (h : Speed x (l • y)) (hc : G.IsConformal (fun _ => Δ))
    (ha : ∀ i, Lowers i x (a i)) (hb : ∀ i, Lowers i y (b i)) (w : Word) :
    ⟪a 1,Word.M G Δ 0 1 w⟫_ℝ =
      l * ⟪b 1,vector G Δ w⟫_ℝ - ⟪a 0,vector G Δ w⟫_ℝ := by
  have hi : Radial.angular (translation w.length 1) 0 1 = translation w.length 0 := by
    funext k
    simp [Radial.angular,translation,axis]
  have hh := h.lower hc (ha 1) w.label w.good
  rw [hi,real_inner_smul_left] at hh
  rw [(hb 1).vector,(ha 0).vector]
  exact hh

theorem Speed.lower₂ (h : Speed x (l • y)) (hc : G.IsConformal (fun _ => Δ))
    (ha : ∀ i, Lowers i x (a i)) (hb : ∀ i, Lowers i y (b i)) :
    Speed (a 2) (l • b 2) := by
  intro w
  have hi : Radial.angular (translation w.length 2) 0 1 = 0 := by
    funext k
    simp [Radial.angular,translation,axis]
  have hh := h.lower hc (ha 2) w.label w.good
  rw [hi,map_zero,inner_zero_right,sub_zero,real_inner_smul_left] at hh
  rw [real_inner_smul_left,(hb 2).vector]
  exact hh.symm

theorem Frequency.lower (h : Frequency l x y) (hc : G.IsConformal (fun _ => Δ))
    (ha : ∀ i, Lowers i x (a i)) (hb : ∀ i, Lowers i y (b i)) :
    Frequency (l-1) (a 0 + b 1) (b 0 - a 1) ∧ Frequency l (a 2) (b 2) ∧
    Frequency (l+1) (a 0 - b 1) (b 0 + a 1) := by
  refine ⟨⟨?_,?_⟩,⟨h.first.lower₂ hc ha hb,h.second.lower₂ hc hb ha⟩,⟨?_,?_⟩⟩
  · intro w
    rw [real_inner_smul_left,inner_sub_left,inner_add_left,
      h.first.lower₀ hc ha hb,h.second.lower₁ hc hb ha]
    ring
  · intro w
    rw [real_inner_smul_left,inner_add_left,inner_sub_left,
      h.second.lower₀ hc hb ha,h.first.lower₁ hc ha hb]
    ring
  · intro w
    rw [real_inner_smul_left,inner_add_left,inner_sub_left,
      h.first.lower₀ hc ha hb,h.second.lower₁ hc hb ha]
    ring
  intro w
  rw [real_inner_smul_left,inner_sub_left,inner_add_left,
    h.second.lower₀ hc hb ha,h.first.lower₁ hc ha hb]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
