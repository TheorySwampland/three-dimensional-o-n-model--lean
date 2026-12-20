module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior
import Mathlib.Tactic.Ring

/-! Weights with two fixed end rows in ising-ii/lateral.md, lines 57–66,
and os/vector/bridge.md, lines 97–105. The bonds disjoint from the rows
being filled contribute a common positive factor. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Prism PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds)

variable {N : ℕ+} {D Ω B : Finset Site} {k : Fin 3}

theorem gated_proportional (β : ℝ) (hD : D ⊆ Ω) (σ : SpinConfiguration N) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : Pattern N D,
      gated β D Ω σ η = c * freeWeight β Ω (fillRegion D σ η) := by
  let S := incidentBonds D ∩ internalBonds Ω
  let E := internalBonds Ω \ S
  have hs : S ⊆ internalBonds Ω := Finset.inter_subset_right
  refine ⟨Real.exp (-(β * energy N E σ)), Real.exp_pos _, fun η => ?_⟩
  let τ := fillRegion D σ η
  have he : energy N E σ = energy N (internalBonds Ω) τ - energy N S τ := by
    simp only [energy_apply, ← Finset.sum_sdiff_eq_sub hs]
    refine Finset.sum_congr rfl fun e h => ?_
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp h
    have ho : e ∉ incidentBonds D := fun h' => hn (Finset.mem_inter.mpr ⟨h', hi⟩)
    have hx : e.1 ∉ D := fun h' => ho (mem_incident.mpr (.inl h'))
    have hy : target e ∉ D := fun h' => ho (mem_incident.mpr (.inr h'))
    simp only [bondValue_apply, τ, fillRegion, dite_eq_right hx, dite_eq_right hy]
  rw [gated_eq_exp β hD, freeWeight_eq_exp, ← Real.exp_add, he]
  change Real.exp (β * energy N S τ) = Real.exp (-(β * (energy N (internalBonds Ω) τ -
    energy N S τ)) + β * energy N (internalBonds Ω) τ)
  congr 1
  ring

theorem gated_column (β : ℝ) (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (n : ℕ)
    (σ : SpinConfiguration N) :
    let D := column k B (t+1) n
    let Ω := column k B t (n+2)
    ∃ c : ℝ, 0 < c ∧ ∀ η : Pattern N D,
      let τ := fillRegion D σ η
      gated β D Ω σ η = c * (kernel N B β (rowAt k B t σ) (rowAt k B (t+1) τ) *
        kernel N B β (rowAt k B (t+(n : ℤ)+2) σ) (rowAt k B (t+1+n) τ) * freeWeight β D τ) := by
  intro D Ω
  have hD : D ⊆ Ω := by
    unfold Ω
    rw [column_succ k B t (n+1), column_split_front]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  obtain ⟨c, hc, he⟩ := gated_proportional β hD σ
  let z := t + (n : ℤ) + 2
  have hz : t+1+(n : ℤ)+1 = z := by unfold z; omega
  have hl : Disjoint (level k B t) D := disjoint_front hB t n
  have hr : Disjoint (level k B z) D := by
    rw [← hz]
    exact (disjoint_last hB (t+1) n).symm
  refine ⟨c * freeWeight β (level k B t) σ * freeWeight β (level k B z) σ,
    mul_pos (mul_pos hc (freeWeight_pos _ _ _)) (freeWeight_pos _ _ _), fun η => ?_⟩
  intro τ
  have hout {u : ℤ} (hd : Disjoint (level k B u) D) :
      ∀ x ∈ (level k B u : Set Site), τ x = σ x :=
    fun _ hx => dite_eq_right (Finset.disjoint_left.mp hd hx)
  have hleft := freeWeight_split β hB t 0 (n+1) τ
  simp only [Nat.cast_zero, add_zero, Nat.zero_add, show 1+(n+1) = n+2 by omega,
    column_zero] at hleft
  have hright := freeWeight_split β hB (t+1) n 0 τ
  simp only [Nat.add_zero, column_zero, hz] at hright
  rw [he η]
  change c * freeWeight β (column k B t (n+2)) τ = _
  rw [hleft, hright, depends_freeWeight β _ (hout hl), depends_freeWeight β _ (hout hr),
    depends_rowAt _ _ _ (hout hl), depends_rowAt _ _ _ (hout hr),
    kernel_symm β (rowAt k B (t+1+n) τ)]
  unfold D z
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
