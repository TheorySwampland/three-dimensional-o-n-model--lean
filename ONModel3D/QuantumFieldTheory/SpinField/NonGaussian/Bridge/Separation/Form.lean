module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Window

/-! Centered ordered two-visit form, for arbitrary backgrounds and
nonnegative finite test weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open Filter StatisticalMechanics.PhaseDiagram XY
open scoped Topology

variable {I : Type}

def order (x y : ℝ) : ℝ := (Real.sqrt x + Real.sqrt y)^2

def form (G : I → ℝ) (K : I → I → ℝ) (i b x y : I) : ℝ :=
  K i b * G x * G y - K i x * K x b * G y - K i y * K y b * G x +
    order (K i x * K x y * K y b) (K i y * K y x * K x b)

def Sharp (G : I → ℝ) (K : I → I → ℝ) (i b : I) : Prop :=
  ∀ (s : Finset I) (w : I → ℝ), (∀ x ∈ s, 0 ≤ w x) →
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * form G K i b x y

private theorem double_sum (s : Finset I) (w f g : I → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x * g y)) =
      (∑ x ∈ s, w x * f x) * (∑ y ∈ s, w y * g y) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_mul_mul_comm _ _ _ _

theorem sharp_of_variance {K B : I → I → ℝ} {i b : I} (G : I → ℝ)
    (h : Window.Variance K i b B)
    (hu : ∀ x y, B x y ≤ order (K i x * K x y * K y b) (K i y * K y x * K x b)) :
    Sharp G K i b := by
  intro s w hw
  let v (x : I) := K i x * K x b
  let t := ∑ x ∈ s, w x * G x
  have h₀ : (∑ x ∈ s, ∑ y ∈ s, w x * w y * (K i b * G x * G y)) =
      K i b * (t*t) := by
    rw [double_sum s w (fun x => K i b * G x) G]
    have he : (∑ x ∈ s, w x * (K i b * G x)) = K i b * t := by
      rw [show t = ∑ x ∈ s, w x * G x from rfl,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he,mul_assoc]
  have h₁ := double_sum s w v G
  have h₂ : (∑ x ∈ s, ∑ y ∈ s, w x * w y * (v y * G x)) =
      t * ∑ x ∈ s, w x * v x := by
    simp_rw [mul_comm (v _) (G _)]
    exact double_sum s w G v
  have hv := h s w t
  have hB := Finset.sum_le_sum (s := s) fun x hx => Finset.sum_le_sum (s := s)
    fun y hy => mul_le_mul_of_nonneg_left (hu x y) (mul_nonneg (hw x hx) (hw y hy))
  simp only [form,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  unfold v at h₁ h₂
  unfold t at h₀ h₂ hv
  linarith only [hv,h₀,h₁,h₂,hB]

theorem sharp_finite {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (P : Charge I)
    (hp : 0 < fourier g.charge J P) (i b : I) (G : I → ℝ) :
    Sharp G (Switch.background g J P) i b := by
  obtain ⟨B,hB⟩ := Window.exists_joint g hJ P hp i b
  exact sharp_of_variance G (hB.variance hJ hp) (hB.ordered hJ hp)

theorem sharp_restrict {Λ : Finset Site} {G : Site → ℝ} {K : Site → Site → ℝ} {i b : ↥Λ}
    (h : Sharp (fun z : ↥Λ => G z.val) (fun x y : ↥Λ => K x.val y.val) i b)
    {s : Finset Site} (hs : s ⊆ Λ) (w : Site → ℝ) (hn : ∀ x ∈ s, 0 ≤ w x) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * form G K i.val b.val x y := by
  let e : ↥s ↪ ↥Λ := ⟨fun x => ⟨x.val,hs x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ↥Λ => x.val) h)⟩
  have ht := h (s.attach.map e) (fun x => w x.val) (by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    exact hn u.val u.property)
  simp only [Finset.sum_map,form] at ht
  simpa only [form,← Finset.sum_attach s] using! ht

theorem sharp_limit {ι : Type} {p : Filter ι} [p.NeBot] {Λ : ι → Finset Site}
    (hΛ : ∀ s, ∀ᶠ n in p, s ⊆ Λ n)
    {G : Site → ℝ} {K : Site → Site → ℝ} {L : ι → Site → Site → ℝ}
    (hl : ∀ x y, Tendsto (fun n => L n x y) p (𝓝 (K x y)))
    (i b : Site) (hf : ∀ᶠ n in p, ∀ (hi : i ∈ Λ n) (hb : b ∈ Λ n),
      Sharp (fun z : ↥(Λ n) => G z.val) (fun x y : ↥(Λ n) => L n x.val y.val)
        ⟨i,hi⟩ ⟨b,hb⟩) : Sharp G K i b := by
  intro s w hn
  have ht (x y : Site) : Tendsto (fun n => form G (L n) i b x y) p (𝓝 (form G K i b x y)) := by
    unfold form order
    exact ((((hl i b).mul_const _ |>.mul_const _).sub (((hl i x).mul (hl x b)).mul_const _)).sub
      (((hl i y).mul (hl y b)).mul_const _)).add
      (((((hl i x).mul (hl x y)).mul (hl y b)).sqrt.add
        (((hl i y).mul (hl y x)).mul (hl x b)).sqrt).pow 2)
  refine ge_of_tendsto (tendsto_finsetSum s fun x _ => tendsto_finsetSum s fun y _ =>
    (ht x y).const_mul (w x * w y)) ?_
  filter_upwards [hΛ (insert i (insert b s)),hf] with n hm he
  exact sharp_restrict (K := L n) (G := G) (he (hm (by simp)) (hm (by simp)))
    (fun x hx => hm (by simp [hx])) w hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
end
