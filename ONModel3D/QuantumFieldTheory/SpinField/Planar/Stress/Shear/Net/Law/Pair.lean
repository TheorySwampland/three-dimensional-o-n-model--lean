module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product

/-! Dominated convergence with two concatenated words gives ordinary
L² convergence, so one point may be excised before radial reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open Critical QFTInfra.Foundation
open Critical.Interaction (Kernel)

variable {μ : FieldLaw 2} {K : Kernel 2} {n : ℕ} {x : Point 2}
open Scaling.Collision

variable {m : ℕ}

def color (hm : HasProducts μ) (l : Fin n → Fin 2) (f : Fin n → RealTest) : Space μ :=
  product hm (fun i => componentTest (l i) (f i))

theorem inner_color (hm : HasProducts μ) (l : Fin n → Fin 2) (u : Fin m → Fin 2)
    (f : Fin n → RealTest) (g : Fin m → RealTest) :
    ⟪color hm l f, color hm u g⟫_ℝ =
      mixedMoment μ (fun i => componentTest (Fin.append l u i) (Fin.append f g i)) := by
  unfold color
  rw [inner_product]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact congrArg (fun a : Fin 2 => componentTest (N := 2) a (f j)) (Fin.append_left l u j).symm
  · simp only [Fin.append_right]
    exact congrArg (fun a : Fin 2 => componentTest (N := 2) a (g j)) (Fin.append_right l u j).symm

theorem inner_color_tendsto (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (l : Fin n → Fin 2) (u : Fin m → Fin 2)
    {g : ℕ → Fin n → RealTest} {f : Fin n → RealTest}
    {G : ℕ → Fin m → RealTest} {F : Fin m → RealTest}
    (hg : ∀ i, Approximates x (fun j => g j i) (f i))
    (hG : ∀ i, Approximates x (fun j => G j i) (F i)) :
    Tendsto (fun j => ⟪color hm l (g j), color hm u (G j)⟫_ℝ) atTop
      (𝓝 ⟪color hm l f, color hm u F⟫_ℝ) := by
  simp_rw [inner_color]
  refine mixed_tendsto (x := x) (g := fun j => Fin.append (g j) (G j)) h (Fin.append l u) ?_
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hg j
  · simpa only [Fin.append_right] using hG j

theorem color_tendsto (hm : HasProducts μ) (h : RepresentsCompactMoments μ K)
    (l : Fin n → Fin 2) {g : ℕ → Fin n → RealTest} {f : Fin n → RealTest}
    (hg : ∀ i, Approximates x (fun j => g j i) (f i)) :
    Tendsto (fun j => color hm l (g j)) atTop (𝓝 (color hm l f)) := by
  have h₁ := inner_color_tendsto hm h l l hg hg
  have h₂ := inner_color_tendsto hm h l l hg
    (G := fun _ => f) (F := f) (fun i => Approximates.constant (hg i).compact)
  let Y := color hm l f
  have he : Tendsto (fun j => ‖color hm l (g j) - Y‖ ^ 2) atTop (𝓝 0) := by
    have hv := ((h₁.sub (h₂.const_mul 2)).add_const (‖Y‖^2))
    simp only [real_inner_self_eq_norm_sq] at hv
    have hr : ‖color hm l f‖^2 - 2*‖color hm l f‖^2 + ‖Y‖^2 = 0 := by unfold Y; ring
    rw [hr] at hv
    exact hv.congr fun j => (norm_sub_sq_real _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
