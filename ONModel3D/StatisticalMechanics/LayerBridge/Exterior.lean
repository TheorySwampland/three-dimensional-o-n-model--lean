module

public import ONModel3D.StatisticalMechanics.LayerBridge.Wall
public import ONModel3D.StatisticalMechanics.LayerBridge.Face
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
import Mathlib.Tactic.Ring

/-! Deleting external bonds in ising-ii/lateral.md, lines 57–73,
and os/vector/bridge.md, lines 97–105. Only edges incident to the
discarded exterior can change the logarithm of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open LayerChain Prism PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open scoped InnerProductSpace

variable {N : ℕ+} {Λ Ω J : Finset Site}

def gated (β : ℝ) (Λ Ω : Finset Site) (σ : SpinConfiguration N) (η : Pattern N Λ) : ℝ :=
  weight β Λ (fun x => if x ∈ Ω then (σ x).val else 0) η

theorem gated_eq_exp (β : ℝ) (hΛ : Λ ⊆ Ω) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    gated β Λ Ω σ η = Real.exp (β *
      energy N (incidentBonds Λ ∩ internalBonds Ω) (fillRegion Λ σ η)) := by
  let u := field Λ (fun x => if x ∈ Ω then (σ x).val else 0) η
  have hu (x : Site) : u x = if x ∈ Ω then (fillRegion Λ σ η x).val else 0 := by
    by_cases hx : x ∈ Λ
    · simp [u, field, fillRegion, hx, hΛ hx]
    · simp [u, field, fillRegion, hx]
  change Real.exp (β * ∑ e ∈ incidentBonds Λ, ⟪u e.1, u (target e)⟫_ℝ) = _
  apply congrArg Real.exp
  apply congrArg (β * ·)
  rw [energy_apply, ← Finset.sum_subset
    (Finset.inter_subset_left (s₁ := incidentBonds Λ) (s₂ := internalBonds Ω))
    (f := fun e => ⟪u e.1, u (target e)⟫_ℝ) ?_]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hx, hy⟩ := mem_internal.mp (Finset.mem_inter.mp he).2
    simp only [hu, ite_eq_left hx, ite_eq_left hy, bondValue_apply]
  · intro e he hn
    by_cases hx : e.1 ∈ Ω
    · have hy : target e ∉ Ω :=
        fun hy => hn (Finset.mem_inter.mpr ⟨he, mem_internal.mpr ⟨hx, hy⟩⟩)
      simp [hu, hy]
    · simp [hu, hx]

theorem abs_log_weight_sub_gated (β : ℝ) (hΛ : Λ ⊆ Ω) (hJ : neighborhood Λ ⊆ Ω ∪ J)
    (σ : SpinConfiguration N) (η : Pattern N Λ) :
    |Real.log (weight β Λ (fun x => (σ x).val) η) - Real.log (gated β Λ Ω σ η)| ≤
      6 * |β| * J.card := by
  let S := incidentBonds Λ ∩ internalBonds Ω
  have hs : S ⊆ incidentBonds Λ := Finset.inter_subset_left
  have hsub : incidentBonds Λ \ S ⊆ incidentBonds J := by
    intro e he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hx, hy⟩ := endpoints_mem he
    apply mem_incident.mpr
    rcases Finset.mem_union.mp (hJ hx) with h | h
    · refine .inr ((Finset.mem_union.mp (hJ hy)).resolve_left fun h' => ?_)
      exact hn (Finset.mem_inter.mpr ⟨he, mem_internal.mpr ⟨h, h'⟩⟩)
    · exact .inl h
  have hc := (Finset.card_le_card hsub).trans (XY.Current.Label.card_incident_le J)
  have he : energy N (incidentBonds Λ) (fillRegion Λ σ η) -
      energy N S (fillRegion Λ σ η) = energy N (incidentBonds Λ \ S) (fillRegion Λ σ η) := by
    simp only [energy_apply, Finset.sum_sdiff_eq_sub hs]
  rw [weight_energy, gated_eq_exp β hΛ, Real.log_exp, Real.log_exp, ← mul_sub, he, abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_energy_le _ _).trans (Nat.cast_le.mpr hc))
    (abs_nonneg β)).trans_eq ?_
  push_cast
  ring

theorem wall_card (k : Fin 3) (L : ℕ) (t : ℤ) (n : ℕ) :
    (wall k L t n).card = (n+1) * (face k (L+1) \ face k L).card :=
  column_card (fun x hx => face_flat k (L+1) x (Finset.mem_sdiff.mp hx).1) t n

theorem card_exterior_column_le (k : Fin 3) (L : ℕ) (t : ℤ) (n : ℕ) :
    (level k (face k L) (t-1) ∪ level k (face k L) (t+n+1) ∪ wall k L t n).card ≤
      2 * (face k L).card + (n+1) * (face k (L+1) \ face k L).card := by
  have hl (s : ℤ) : (level k (face k L) s).card = (face k L).card := Finset.card_map _
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_)
  rw [hl, hl, wall_card, two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
end
