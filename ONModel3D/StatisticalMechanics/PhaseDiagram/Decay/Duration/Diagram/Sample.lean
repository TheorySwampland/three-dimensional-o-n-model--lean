module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Grid
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! Finite sampling of a vector with independent coordinates. A separate large coefficient
for each marked difference suffices to control the product of these differences. The
differences need not be independent. This is the geometric-mean argument of (5)-(6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Function

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n : ℕ}

theorem prod_update (i : ι) (g : (ι → Fin (m + 1)) → ℝ) :
    ∏ ω, ∏ j, g (update ω i j) = (∏ ω, g ω) ^ (m + 1) := by
  let Ω := (ι → Fin (m + 1)) × Fin (m + 1)
  let swap : Ω → Ω := fun p => (update p.1 i p.2, p.1 i)
  have hinv : Involutive swap := by
    rintro ⟨ω, j⟩
    simp [swap]
  have he := Equiv.prod_comp (hinv.toPerm) (fun p => g p.1)
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at he
  simpa only [Involutive.coe_toPerm, swap, prod_const, card_univ, Fintype.card_fin, prod_pow]
    using he

theorem prod_sample (hm : 0 < m) (g : (ι → Fin (m + 1)) → ℝ) (i : ι)
    (hg : ∀ ω j k, |(j.val : ℝ) - k.val| ≤ m * (g (update ω i j) + g (update ω i k))) :
    rate ^ Fintype.card (ι → Fin (m + 1)) ≤ ∏ ω, cutoff m (g ω) := by
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m)
    (prod_nonneg fun _ _ => cutoff_nonneg _ _) ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← prod_update i (fun ω => cutoff m (g ω))]
  rw [← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => pow_nonneg rate_pos.le _) fun ω _ =>
    grid hm (fun j => g (update ω i j)) (hg ω)

theorem joint_sample (hm : 0 < m) (hδ : (1 / 2 : ℝ) ^ m < rate ^ n)
    (g : Fin n → (ι → Fin (m + 1)) → ℝ)
    (hg : ∀ e, ∃ i, ∀ ω j k, |(j.val : ℝ) - k.val| ≤
      m * (g e (update ω i j) + g e (update ω i k))) :
    ∃ ω, rate ^ n ≤ ∏ e, g e ω := by
  let G (ω) := ∏ e, cutoff m (g e ω)
  have h0 (ω) : 0 ≤ G ω := prod_nonneg fun _ _ => cutoff_nonneg _ _
  obtain ⟨ω, hω⟩ := Finite.exists_max G
  have h1 : rate ^ n ≤ G ω := by
    let M := Fintype.card (ι → Fin (m + 1))
    have h2 : 0 < M := Fintype.card_pos
    refine le_of_pow_le_pow_left₀ h2.ne' (h0 ω) ?_
    calc _ = ∏ _e : Fin n, rate ^ M := by
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ ∏ e, ∏ ξ, cutoff m (g e ξ) := prod_le_prod₀ (fun _ _ => pow_nonneg rate_pos.le _)
          fun e _ => (hg e).elim fun i hi => prod_sample hm (g e) i hi
      _ = ∏ ξ, G ξ := prod_comm
      _ ≤ ∏ _ξ : ι → Fin (m + 1), G ω := prod_le_prod₀ (fun ξ _ => h0 ξ) fun ξ _ => hω ξ
      _ = _ := by rw [prod_const, card_univ]
  refine ⟨ω, h1.trans (prod_le_prod₀ (fun _ _ => cutoff_nonneg _ _) fun e _ => ?_)⟩
  have he : (1 / 2 : ℝ) ^ m < cutoff m (g e ω) := by
    refine hδ.trans_le (h1.trans ?_)
    unfold G
    rw [← mul_prod_erase _ _ (mem_univ e)]
    exact mul_le_of_le_one_right (cutoff_nonneg _ _)
      (prod_le_one₀ (fun _ _ => cutoff_nonneg _ _) fun _ _ => cutoff_le _ _)
  have he' := (lt_max_iff.mp he).resolve_left (lt_irrefl _)
  exact max_le (he'.le.trans (min_le_right _ _)) (min_le_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
