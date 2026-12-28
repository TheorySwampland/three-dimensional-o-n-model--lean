module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Center

/-! Induction on the normal order. The only call in a lower
dimension is on the product of the inherited divisor with the
even power profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter UniqueCFT.Rigidity.Hadamard
open scoped Topology

def Dimension (k : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι], Fintype.card ι = k → ∀ {f : (ι → ℝ) → ℝ},
    AnalyticAt ℝ f 0 → (¬∀ᶠ y in 𝓝 0, f y = 0) → Resolves f

variable {ι : Type} [Fintype ι] {m k : ℕ} {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ}

theorem Centered.resolve (h : Centered m f) (hk : Fintype.card ι = k) (hD : Prepared D)
    (hd : Dimension k) (ih : ∀ j ≤ m, Regular k j) :
    Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * f z) := by
  let q := profile order (low (m := m) f)
  by_cases hz : ∀ᶠ x in 𝓝 0, q x = 0
  · exact h.pure hD hz
  have hl (i : Fin m) : AnalyticAt ℝ (low f i) 0 := analytic_coeff h.analytic _
  have hq : AnalyticAt ℝ q 0 := profile_analytic _ hl
  have hn : ¬∀ᶠ x in 𝓝 0, D x * q x = 0 := fun he =>
    hz ((germ_mul hD.analytic hq he).resolve_left hD.not_zero)
  intro z ht
  have hx : Tendsto (fun i => (z i).1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp ht
  have ht' : Tendsto (fun i => (z i).2) atTop (𝓝 0) := (continuous_snd.tendsto _).comp ht
  obtain ⟨κ,_,y,π,σ,a,g,hκ,hπ,hD',hg,hg',he⟩ :=
    weighted hl hD.analytic (m+1).factorial_ne_zero order_ne gap_order
      (hd hk (hD.analytic.mul hq) hn _ hx)
  obtain ⟨F⟩ := h.form hπ.analytic hπ.zero hg hg' he
  have hk' : Fintype.card κ = k := by simpa only [Module.finrank_pi,hk] using hκ
  have hp := hπ.prod ht'
  apply hp.solve
  · rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,hk,hk']
  exact F.resolve hD' hk' ih _ hp.near

theorem translate {b : (ι → ℝ) → ℝ} (hb : AnalyticAt ℝ b 0) (h₀ : b 0 = 0)
    (h : Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * shifted b f z)) :
    Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * f z) := by
  let π := fun z : (ι → ℝ) × ℝ => (z.1,b z.1 + z.2)
  let ψ := fun z : (ι → ℝ) × ℝ => (z.1,z.2 - b z.1)
  have ha : AnalyticAt ℝ (fun z : (ι → ℝ) × ℝ => b z.1) 0 :=
    hb.comp_of_eq analyticAt_fst rfl
  have hp : AnalyticAt ℝ π 0 := analyticAt_fst.prod (ha.add analyticAt_snd)
  have hq : AnalyticAt ℝ ψ 0 := analyticAt_fst.prod (analyticAt_snd.sub ha)
  have hz : ψ 0 = 0 := Prod.ext rfl (by change (0:ℝ)-b 0 = 0; rw [h₀,sub_zero])
  intro z ht
  have hy := hq.continuousAt.tendsto.comp ht
  rw [hz] at hy
  have hu : Pull z (ψ ∘ z) π id := by
    refine ⟨tendsto_id,hy,hp,Prod.ext rfl ?_,Eventually.of_forall fun n => ?_⟩
    · change b 0 + 0 = 0
      rw [h₀,zero_add]
    simp [π,ψ]
  exact hu.resolve rfl h

theorem regular (hd : Dimension k) (n : ℕ) : Regular k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hk D hD f hf hn
    cases n with
    | zero =>
      have hs : Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * (z.2^0 * f z)) :=
        product 0 hD hf hn
      simpa only [pow_zero,one_mul] using hs
    | succ m =>
      have hi : ∀ j ≤ m, Regular k j := fun j hj => ih j (by omega)
      by_cases hl : ∃ j ≤ m, coeff f j 0 ≠ 0
      · obtain ⟨j,hj,he⟩ := hl
        exact hi j hj hk hD hf he
      push Not at hl
      obtain ⟨b,hb,hz,hc,_⟩ := center m hf (hl m le_rfl) hn
      apply translate hb hz
      have ha : AnalyticAt ℝ f (0,b 0 + 0) := by rw [hz,zero_add]; exact hf
      have hg : Centered m (shifted b f) := by
        refine ⟨analytic_shifted ha hb,?_,hc,?_⟩
        · rwa [coeff_shifted hf hb hz]
        intro i
        rw [coeff_shifted hf hb hz]
        exact hl _ i.isLt.le
      exact hg.resolve hk hD hd hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
