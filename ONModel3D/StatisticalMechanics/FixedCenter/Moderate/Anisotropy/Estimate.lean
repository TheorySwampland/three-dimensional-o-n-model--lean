module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Local
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Low
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Shift
import Mathlib.Tactic.Linarith

/-! The planar anisotropy of a pendant at a fixed scale of the block averages,
critical-state/work/moderate.md, section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram

variable {N : ℕ+} {β C s h : ℝ} {k : ℕ} {a b c : Fin N}


theorem estimate (hβ : 0 ≤ β) (hC : 0 < C) (hD : Dominated β (fun t : Spin N => t.val b) C)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h)
    {K : DyadicTorus k → DyadicTorus k → ℝ} {B D : ℝ} (hB : 0 < B)
    (hK : ∀ w : DyadicTorus k → ℝ, ∃ g : DyadicTorus k × Fin 3 → ℝ,
      (∀ f, ∑ x, w x * gap K f x = across g f) ∧ ∑ e, g e ^ 2 ≤ B * ∑ x, w x ^ 2)
    (hK' : ∀ x, ∃ g : DyadicTorus k × Fin 3 → ℝ,
      (∀ f, ∑ y, K x y * f y - (∑ y, f y) / Fintype.card (DyadicTorus k) = across g f) ∧
      ∑ e, g e ^ 2 ≤ D) :
    mean (dyadicAction β a b k s h)
        (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤
      96 * C * B * s + (96 * C * D + 16 / (h * Fintype.card (DyadicTorus k)) +
        576 * (h + s) ^ 2 + 216 * h ^ 2 + 3456 * Real.exp 2 * s) := by
  obtain ⟨κ, hκ1, hκ⟩ := exists_slope N
  let p := dyadicProjection k
  let H := pendantAction (N := N) β p a b 0 h
  let z := axes (N := N) (T := DyadicTorus k) a b
  let V : ℝ := Fintype.card (DyadicTorus k)
  have hV : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hH : Continuous H := continuous_pendantAction β p a b 0 h
  have hz : ∀ i, Continuous (z i) := continuous_axes a b
  have hz1 : ∀ i σ, |z i σ| ≤ 1 := abs_axes_le a b
  have hl : lump H z s = dyadicAction β a b k s h := lump_eq β p s h
  let E : ℝ := 96 * C * D + 16 / (h * V) + 576 * (h + s) ^ 2 + 216 * h ^ 2 +
    3456 * Real.exp 2 * s
  let u (q : (DyadicTorus k ⊕ DyadicTorus k → ℝ) × (Vertex (DyadicTorus k) → Spin N))
      (x : DyadicTorus k) : ℝ := gap K (fun y => mean (lift H z s q.1) (site b y)) x ^ 2
  have hsm (y : DyadicTorus k) :
      Tame fun q : (DyadicTorus k ⊕ DyadicTorus k → ℝ) × (Vertex (DyadicTorus k) → Spin N) =>
        mean (lift H z s q.1) (site b y) :=
    tame_mean (F := fun q => site b y q.2) hH hz (tame_spin (continuous_site b y))
  have hu (x : DyadicTorus k) : Tame fun q => u q x := by
    have h1 := (hsm x).sub (tame_sum Finset.univ fun y _ => (hsm y).const_mul (K x y))
    simp only [u, sq]
    exact h1.mul h1
  have hF (x : DyadicTorus k) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (σ (.inr x)).val b ^ 2 - (σ (.inr x)).val c ^ 2 :=
    (((continuous_value b).comp (continuous_apply (Sum.inr x))).pow 2).sub
      (((continuous_value c).comp (continuous_apply (Sum.inr x))).pow 2)
  have hQ (x : DyadicTorus k) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
      (κ * ∑ y, K x y * site b y σ) ^ 2 :=
    ((continuous_finsetSum _ fun y _ => (continuous_site b y).const_mul _).const_mul κ).pow 2
  have hx (x : DyadicTorus k) : mean (dyadicAction β a b k s h)
      (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) ≤
        4 * joint H z s (fun q => u q x) + E := by
    have h0 := mean_pendant β p a b s h (fun t : Spin N => t.val b ^ 2 - t.val c ^ 2) x
    have h1 := joint_tower_spin hH hz hs (hF x)
    rw [hl] at h1
    have t1 := tame_mean (F := fun q => (q.2 (.inr x)).val b ^ 2 - (q.2 (.inr x)).val c ^ 2)
      (s := s) hH hz (tame_spin (hF x))
    have t2 := tame_mean (F := fun q => (κ * ∑ y, K x y * site b y q.2) ^ 2)
      (s := s) hH hz (tame_spin (hQ x))
    have t3 (i : DyadicTorus k ⊕ DyadicTorus k) : Tame fun q :
        (DyadicTorus k ⊕ DyadicTorus k → ℝ) × (Vertex (DyadicTorus k) → Spin N) => q.1 i ^ 2 := by
      simp only [sq]
      exact (tame_noise i).mul (tame_noise i)
    have t4 := ((t3 (.inl x)).add (t3 (.inr x))).const_mul (432 * s)
    have t5 := (tame_const (216 * h ^ 2)).add t4
    have t6 := ((hu x).const_mul 4).add (t2.const_mul 4)
    have h2 := joint_mono (s := s) hH hz t1 (t6.add t5) fun q =>
      mean_lift_le hβ hca hcb hs hh.le hκ1 hκ K q.1 x
    rw [joint_add hH hz t6 t5, joint_add hH hz ((hu x).const_mul 4) (t2.const_mul 4),
      joint_add hH hz (tame_const _) t4, joint_const hH hz hs, joint_const_mul, joint_const_mul,
      joint_const_mul, joint_add hH hz (t3 (.inl x)) (t3 (.inr x)),
      joint_tower_spin hH hz hs (hQ x), hl] at h2
    obtain ⟨g, hg, hg2⟩ := hK' x
    have h3 : mean (dyadicAction β a b k s h) (fun σ => (κ * ∑ y, K x y * site b y σ) ^ 2) ≤ _ :=
      mean_block_sq_le (β := β) hC hD hab hs hh hκ1 hκ x hg hg2
    have h4 := joint_noise_sq hH hz hs hs1 hz1 (.inl x)
    have h5 := joint_noise_sq hH hz hs hs1 hz1 (.inr x)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) (show 0 ≤ 432 * s by positivity)
    have h7 : 16 / (h * V) = 4 * (4 / (h * V)) := by ring
    have h8 := h0.symm.trans h1.symm
    change mean (dyadicAction β a b k s h) _ = _ at h8
    rw [h8]
    refine h2.trans ?_
    dsimp only [E]
    rw [h7]
    linarith
  have hP := joint_prediction_le (N := N) (β := β) (b := b) (z := z)
    (ψ := fun t => h * t.val a + 0 * planar a b t) hC hD
    (((continuous_value a).const_mul h).add ((continuous_planar a b).const_mul 0)) hs hz hz1 hB hK
  rw [show common β (fun t : Spin N => h * t.val a + 0 * planar a b t) k = H from
    (pendantAction_eq β p a b 0 h).symm] at hP
  change joint H z s (fun q => ∑ x, u q x) ≤ _ at hP
  rw [joint_sum hH hz Finset.univ hu] at hP
  have hS := Finset.sum_le_sum fun (x : DyadicTorus k) (_ : x ∈ Finset.univ) => hx x
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum] at hS
  have hc : ((Fintype.card (DyadicTorus k ⊕ DyadicTorus k) : ℕ) : ℝ) = 2 * V := by
    rw [Fintype.card_sum]
    push_cast
    exact (two_mul _).symm
  rw [hc] at hP
  refine le_of_mul_le_mul_left ?_ hV
  refine hS.trans ?_
  change 4 * _ + V * E ≤ V * (96 * C * B * s + E)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
