module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Curve

/-! # The scalar and single-tensor variations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Single (Killing localAction)
open ScalarStressKernel (dimension transform)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {V U : Point 2 → Point 2}

theorem smooth (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) : DifferentiableAt ℝ (G n l) x :=
  ((hg.smooth n l).contDiffAt
    ((Fixed.Construction.isOpen_injective_config _).mem_nhds hx)).differentiableAt (by simp)

/-- The linear polarization is needed only along the open set of
separated configurations. -/
theorem linear (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {y : Config 2 (n+1)} (hy : Function.Injective y) :
    IsLinearMap ℝ (fun A => word G A l y) := by
  have h := (hg.stress _ (Fin.cons (.inr 0) (.inl ∘ l)) _ hy 0).1
  simp only [Function.update_eq_self, Fin.update_cons_zero] at h
  exact h

namespace Curve

variable (P : Curve V)
include P

theorem scalar (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Function.Injective x) :
    (∑ i, localAction Δ (G n (.inl ∘ l)) x V i) = 0 := by
  have h := P.along (smooth hg (.inl ∘ l) hx)
  rw [← add_zero (fderiv ℝ (G n (.inl ∘ l)) x (V ∘ x))] at h
  have he := P.total hg (.inl ∘ l) hx (c := 0) h
  rw [add_zero] at he
  exact he

theorem tensor (hg : G.IsConformal (fun _ => Δ)) (A : Tensor) (l : Fin n → Fin 2)
    {y : Config 2 (n+1)} (hy : Function.Injective y) :
    atHead G A l y V + (∑ i : Fin n, localAction Δ (word G A l) y V i.succ) = 0 := by
  let f := fun t B => word G B l (P.point t ∘ y)
  let g := fun B => fderiv ℝ (word G B l) y (V ∘ y)
  let p := fun t => P.frame t (y 0) * A * (P.frame t (y 0)).transpose
  have hl : ∀ᶠ t in 𝓝 0, IsLinearMap ℝ (f t) :=
    (P.separated hy).mono fun _ ht => linear hg l ht
  have hd (B : Tensor) : HasDerivAt (fun t => f t B) (g B) 0 :=
    P.along (smooth hg (Fin.cons (.inr B) (.inl ∘ l)) hy)
  have hm := Chart.moving (p := p) (q := bracket V (y 0) A) hl hd (P.spin (y 0) A)
  rw [show p 0 = A by simp [p,P.frame_zero]] at hm
  simp only [f,g,P.initial] at hm
  let L : Fin (n+1) → Fin 2 ⊕ Tensor := Fin.cons (.inr A) (.inl ∘ l)
  have he (t : ℝ) : (fun i => transform (P.frame t (y i)) (L i)) =
      Fin.cons (.inr (p t)) (.inl ∘ l) := by
    funext i
    cases i using Fin.cases <;> simp [L,p,transform]
  have h := P.total hg L hy (c := word G (bracket V (y 0) A) l y) (by
    simp only [he]
    exact hm)
  rw [Fin.sum_univ_succ] at h
  have h₀ : dimension (fun _ : Fin 2 => Δ) (L 0) = 3 := by
    norm_num [L,dimension]
  have h₁ (i : Fin n) : dimension (fun _ => Δ) (L i.succ) = Δ := by
    simp [L,dimension]
  simp only [h₀,h₁] at h
  change localAction 3 (word G A l) y V 0 +
    (∑ i : Fin n, localAction Δ (word G A l) y V i.succ) +
      word G (bracket V (y 0) A) l y = 0 at h
  rw [add_right_comm,localAction,div_self (by norm_num : (3:ℝ) ≠ 0),one_mul] at h
  exact h

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction.Global
end
