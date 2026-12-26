module

public import ONModel3D.StatisticalMechanics.Cylinder.Extension.Cauchy
public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Result

/-! Take a nonvanishing point attaining the vacuum-weighted norm and sum over all coordinate planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension

open MeasureTheory Filter
open PhaseDiagram
open FixedCenter.Large
open Charge (Turn motion)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L d : ℕ+} {β b r M B E : ℝ} {i j : Fin N}

variable {f g : Wave N L} {A : ℝ} {z : ℂ}

variable {R : Action N d} {p : Option Momentum} {F : Carrier d →ₗ[ℂ] Wave N L}

variable {c : ℝ}
open Casimir (D)

theorem Weight.maximum (hf : Weight β b f) (hg : g ≠ 0) :
    ∃ (A : ℝ) (s : Layer N L), 0 < A ∧ Below f A g ∧ ‖g s‖ = A * (f s).re := by
  have hne : ∃ t, g t ≠ 0 := by
    by_contra! ht
    exact hg (ContinuousMap.ext ht)
  obtain ⟨t, ht⟩ := hne
  let H : Layer N L → ℝ := fun u => ‖g u‖ / (f u).re
  have hd : Continuous H := g.continuous.norm.div (Complex.continuous_re.comp f.continuous)
    (fun u => (hf.pos u).ne')
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMaxOn ⟨t, Set.mem_univ _⟩ hd.continuousOn
  exact ⟨H s, s, (div_pos (norm_pos_iff.mpr ht) (hf.pos t)).trans_le (hs (Set.mem_univ t)),
    fun u => (div_le_iff₀ (hf.pos u)).mp (hs (Set.mem_univ u)),
    (div_mul_cancel₀ _ (hf.pos s).ne').symm⟩

def rate (N : ℕ+) (β B : ℝ) := (N.val : ℝ)^2 * Real.exp (2 * β + B)^2

theorem rate_nonneg (N : ℕ+) (β B : ℝ) : 0 ≤ rate N β B := by
  unfold rate
  positivity

theorem triangle (S : Fin N → Fin N → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, i < j → ‖S i j‖ ≤ K) :
    ‖∑ i, ∑ j ∈ Finset.Ioi i, S i j‖ ≤ (N.val : ℝ)^2 * K := by
  have hi (i : Fin N) : ‖∑ j ∈ Finset.Ioi i, S i j‖ ≤ (N.val : ℝ) * K := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
      h i j (Finset.mem_Ioi.mp hj)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hK
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, mul_assoc]

theorem Weight.casimir_le (hf : Weight β b f) (hβ : 0 ≤ β) (hE : (L.val : ℝ) * E ≤ B)
    (hR : IsType R) (hc : HasCasimir R c) (hF : IsCopy β b R p E F) (hn : F ≠ 0) :
    c ≤ rate N β B * L.val := by
  obtain ⟨v,hv⟩ : ∃ v, F v ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  obtain ⟨A,s,hA,hv',hs⟩ := hf.maximum hv
  let Y := Real.exp (2 * β + B) * Real.sqrt L.val
  have hs' := hf.pos s
  have hh (i j : Fin N) (h : i < j) :
      ‖F (D hR i j (D hR i j v)) s‖ ≤ Y * (Y * A) * (f s).re :=
    hf.generator hβ hE hF h.ne _ (Casimir.hasDerivAt_rot hR h.ne _)
      (hf.generator hβ hE hF h.ne v (Casimir.hasDerivAt_rot hR h.ne _) hv') s
  have ht := triangle (fun i j => F (D hR i j (D hR i j v)) s)
    (K := Y * (Y * A) * (f s).re) (by unfold Y; positivity) hh
  have he := congrArg (fun w => F w s) (Casimir.equation hR hc v)
  simp only [map_neg, map_sum, ContinuousMap.neg_apply, ContinuousMap.sum_apply, map_smul,
    ContinuousMap.smul_apply] at he
  rw [← norm_neg, he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Casimir.nonneg hR hc),
    hs] at ht
  apply le_of_mul_le_mul_right _ (mul_pos hA hs')
  refine ht.trans_eq ?_
  have hY : Y^2 = Real.exp (2 * β + B)^2 * L.val := by
    unfold Y
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold rate
  linear_combination (N.val : ℝ)^2 * A * (f s).re * hY

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Extension
end
