module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Bayes

/-! The ordinary erased subspace is stable under prediction. A
Poisson operator preserving that subspace lifts its preimages to
the full formal kernel by the idempotent conditional operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Module MvPowerSeries Reference.Action Reference.Action.Series Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Module.End ℝ E} {e : E} {q : Dual ℝ E} {Q : Series ι (Dual ℝ E)}
    {F b : ι → MvPowerSeries ι ℝ} {A : (ι →₀ ℕ) → Module.End ℝ E}
    {Γ : Site → (ι →₀ ℕ) → Module.End ℝ E} {π : Site → Site}

theorem stable (hc : Conditioning b A Γ π) (hb : ∀ i, constantCoeff (b i) = 0)
    {x : E} (hx : Γ 0 0 x = 0) : Γ 0 0 (A 0 x) = 0 := by
  have hp : π 0 = 0 := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hc.root 0)
    have he := hn (n+1) (Nat.le_succ _)
    rwa [Function.iterate_succ_apply',hn n le_rfl] at he
  have h := congrArg (term 0) (hc.erase 0 x)
  simp only [hp,lift_initial,backward_initial hb,initial,hx,map_zero] at h
  exact h.symm

theorem Poisson.resolves (h : Poisson (A 0) D q e) (hc : Conditioning b A Γ π)
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step F) (b i) = X i)
    (hl : Law F A q e Q)
    (hq : ∀ x, q (Γ 0 0 x) = q x)
    (hd : ∀ x, A 0 (D x) = D (A 0 x))
    (hk : ∀ x, Γ 0 0 x = 0 → Γ 0 0 (D x) = 0) :
    Resolves (hc.system (step_zero hz) hb hab (hl.reverse hz hb hab)) := by
  let R := hc.system (step_zero hz) hb hab (hl.reverse hz hb hab)
  intro w hw
  let x := term 0 w
  have hx : Γ 0 0 x = 0 := (lift_initial (Γ 0) w).symm.trans
    ((congrArg (term 0) hw).trans (map_zero _))
  let y : Series ι E := embed (D x)
  let u := y - R.condition 0 y
  have hu : term 0 u = D x := by
    change term 0 (embed (D x) - lift (Γ 0) (embed (D x))) = D x
    rw [map_sub,lift_initial,initial,hk x hx,sub_zero]
  have he : q x = 0 := by rw [← hq x,hx,map_zero]
  refine ⟨u,R.centered 0 y,?_⟩
  change term 0 (u - backward b A u) = x
  rw [map_sub,backward_initial hb,hu,hd,h.inverse,he,zero_smul,sub_zero]

theorem Law.carries {Z : Type} [Fintype Z] {m : ℕ} {K : Reference.Channel m Z}
    {M : Mask Z E} (hl : Law F A q e Q)
    (h : Poisson (A 0) D q e) (hc : Conditioning b A Γ π) (hi : Insertion b A Γ M K)
    (hz : ∀ i, constantCoeff (F i) = 0) (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (hab : ∀ i, subst (step F) (b i) = X i)
    (hq : ∀ x, q (Γ 0 0 x) = q x) (hm : ∀ x, A 0 (D x) = D (A 0 x))
    (hk : ∀ x, Γ 0 0 x = 0 → Γ 0 0 (D x) = 0)
    (h₁ : ∀ d, d ≠ 0 → A d e = 0) :
    Carries K (fun x => reading Q (embed (M.mark x.1 x.2 e))) F := by
  have hu := h.resolves hc hz hb hab hl hq hm hk
  have hx := hi.bayes hc (step_zero hz) hb hab (hl.reverse hz hb hab)
  have ht := hx.carries hz hd (hu.decays hz hd) (embed e) (Series.fixed hb h.constant h₁)
  have he : (M.events ι).law (hc.system (step_zero hz) hb hab (hl.reverse hz hb hab)) (embed e) =
      fun x => reading Q (embed (M.mark x.1 x.2 e)) := by
    funext x
    exact congrArg (reading Q) (linear_embed (M.mark x.1 x.2) e)
  rwa [he] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
