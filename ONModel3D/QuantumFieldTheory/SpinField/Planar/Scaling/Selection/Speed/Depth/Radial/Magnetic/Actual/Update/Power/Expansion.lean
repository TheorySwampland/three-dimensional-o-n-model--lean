module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Panel

/-! Finite homogeneous expansions without a topology on the full
layer space. Each test family has one expansion for all real weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset
open scoped Classical

variable {E F G W : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    [AddCommGroup W] [Module ℝ W] {d : ℕ} {p q : E → F}

/-- Ordered coefficients on the span of each finite family. -/
def Form (d : ℕ) (p : E → F) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] (v : I → E), ∃ L : (Fin d → I) → F,
    ∀ a : I → ℝ, p (∑ i, a i • v i) = ∑ w, (∏ i, a (w i)) • L w

theorem Form.map (h : Form d p) (g : F →ₗ[ℝ] G) : Form d (fun x => g (p x)) := by
  intro I _ v
  obtain ⟨L,hL⟩ := h v
  refine ⟨fun w => g (L w),fun a => ?_⟩
  simp only [hL,map_sum,map_smul]

theorem Form.pre (h : Form d p) (g : G →ₗ[ℝ] E) : Form d (fun x => p (g x)) := by
  intro I _ v
  obtain ⟨L,hL⟩ := h (g ∘ v)
  refine ⟨L,fun a => ?_⟩
  simp only [map_sum,map_smul]
  exact hL a

theorem Form.add (hp : Form d p) (hq : Form d q) : Form d (fun x => p x + q x) := by
  intro I _ v
  obtain ⟨L,hL⟩ := hp v
  obtain ⟨U,hU⟩ := hq v
  exact ⟨L+U,fun a => by simp only [hL,hU,Pi.add_apply,smul_add,sum_add_distrib]⟩

theorem Form.pair {r : E → G} (hp : Form d p) (hr : Form d r) :
    Form d (fun x => (p x,r x)) := by
  intro I _ v
  obtain ⟨L,hL⟩ := hp v
  obtain ⟨U,hU⟩ := hr v
  refine ⟨fun w => (L w,U w),fun a => Prod.ext ?_ ?_⟩
  · simp only [hL,Prod.fst_sum,Prod.smul_fst]
  simp only [hU,Prod.snd_sum,Prod.smul_snd]

theorem Form.next (h : Form d p) (g : E →ₗ[ℝ] G) (B : G →ₗ[ℝ] F →ₗ[ℝ] W) :
    Form (d+1) (fun x => B (g x) (p x)) := by
  intro I _ v
  obtain ⟨L,hL⟩ := h v
  let A (w : Fin (d+1) → I) := B (g (v (w 0))) (L (fun i => w i.succ))
  refine ⟨A,fun a => ?_⟩
  let e : I × (Fin d → I) ≃ (Fin (d+1) → I) := Fin.consEquiv (fun _ => I)
  change B (g (∑ i, a i • v i)) (p (∑ i, a i • v i)) = _
  rw [hL,map_sum g,map_sum B,LinearMap.sum_apply,← e.sum_comp
    (fun w => (∏ i, a (w i)) • A w),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul g,map_smul B,LinearMap.smul_apply,map_sum,smul_sum]
  refine sum_congr rfl fun w _ => ?_
  change a i • B (g (v i)) ((∏ j, a (w j)) • L w) =
    (∏ j, a ((Fin.cons i w : Fin (d+1) → I) j)) • A (Fin.cons i w)
  simp only [map_smul,smul_smul,A,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem Form.scale (h : Form d p) (c : ℝ) (x : E) : p (c • x) = c^d • p x := by
  obtain ⟨L,hL⟩ := h (fun _ : Unit => x)
  have h₁ := hL (fun _ => (1:ℝ))
  have h₂ := hL (fun _ => c)
  simp only [one_smul,Fintype.sum_unique,prod_const,card_univ,Fintype.card_fin,one_pow] at h₁ h₂
  rw [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
