module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Point

/-! Position cost for a table in a full box or with a fixed extra insertion.
Only the differences of the actual base positions enter the rank integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant Cumulant.Model Table.Position Table.Layer

variable {ι : Type} [DecidableEq ι] {x : ι → Site} {P : Param}

/-- The nine projection tests apply also in a block containing the fixed
insertion when the test ignores that insertion. -/
theorem blocked {g : ℝ} {C : Finset (Option ι)} {i : ι} (h : ¬ Apart x ∅ g C i) (a : Fin 9) :
    ∃ k, k ≠ i ∧ some k ∈ C ∧
      |Count.pair a (Count.point (Count.position x) i - Count.point (Count.position x) k)| ≤ g := by
  have h' : ¬ Apart x ∅ g (C.erase none) i := by
    rintro ⟨n,hn,hs,-⟩
    exact h ⟨n,hn,fun k hk hC => hs k hk (mem_erase.mpr ⟨by simp,hC⟩),fun _ => .inl (by simp)⟩
  obtain ⟨k,hk,hC,hg⟩ := Count.blocked (notMem_erase _ _) h' a
  exact ⟨k,hk,(mem_erase.mp hC).2,hg⟩

variable [Fintype ι] {D : Finset (Finset (Option ι))}

/-- Energy of the table of projected pair differences. -/
def energy (L : ℝ) (x : ι → Site) : ℝ :=
  Table.Position.energy (Count.rows fun _ _ => False) (Count.offset (fun _ _ => False) 0) L
    (Count.position x)

/-- Every block initially crosses any stable cluster that it meets. -/
def Wide (M L : ℝ) (D : Finset (Finset (Option ι))) (x : ι → Site) : Prop :=
  M ≤ L → ∀ C ∈ D, none ∈ C ∨ ∃ u v c, some u ∈ C ∧ some v ∈ C ∧ L < |(x u c : ℝ) - x v c|

/-- The rank part of the bound for one, unsquared, term. -/
def weight (M L : ℝ) (x : ι → Site) : ℝ :=
  Real.exp (((1 - 1/10^4) * energy L x + 100 * Fintype.card ι * Real.log M) / 2)

omit [DecidableEq ι] in
theorem weight_sq {M L : ℝ} (hM : 0 < M) (x : ι → Site) :
    weight M L x ^ 2 = Real.exp ((1 - 1/10^4) * energy L x) * M ^ (100 * Fintype.card ι) := by
  rw [weight, ← Real.exp_natCast_mul, ← Real.exp_log (pow_pos hM (100 * Fintype.card ι)),
    Real.log_pow, ← Real.exp_add]
  congr 1
  push_cast
  ring

theorem cost_weight (hM : 15 ≤ (P.M:ℝ)) (hd : (Fintype.card ι : ℝ) ≤ P.M)
    (hρ₀ : 0 ≤ P.ρ) (hρ : P.ρ ≤ 1.0001) (hε : 0 ≤ P.ε) (hε' : P.ε ≤ 1/10^6)
    (hL : 1 ≤ P.L) (hJ : ∀ l ∈ Icc 1 P.J, upper P.M P.L P.ε 11 l ≤ P.L)
    (hJL : (P.M:ℝ)^P.J ≤ P.L) (hD : Family D) (hc : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hw : Wide P.M P.L D x) {t : ℕ} {s : State ι} (hs : Reach (frame P x ∅) 0 P.J (initial D) t s) :
    cost P.M P.L P.ρ P.ε P.J t s ≤ weight P.M P.L x := by
  have hM1 : 1 ≤ (P.M:ℝ) := by linarith
  have hB := Count.cost_active (K := frame P x ∅) (mask := fun _ _ => False) (τ := 0) (Λ := 1)
    hM hd hρ₀ hρ hε hε' hL hJ univ (by simp) (by simp) (fun _ _ => trivial) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ hf => blocked hf) hD hc (fun hj C hC => by
      have hML : (P.M:ℝ) ≤ P.L := (le_self_pow₀ hM1 (by omega)).trans hJL
      rcases hw hML C hC with h | ⟨u,v,c,hu,hv,h⟩
      · exact .inl h
      exact .inr ⟨u,v,c,hu,hv,hJL.trans_lt h⟩) hs
  have hp : 0 < cost P.M P.L P.ρ P.ε P.J t s := by unfold cost; positivity
  have hth := Count.thin_nonneg (univ : Finset ι)
  have hm := Real.log_nonneg hM1
  have hh := le_trans (le_add_of_nonneg_right (mul_nonneg hm (mul_nonneg hth (Nat.cast_nonneg _)))) hB
  rw [← Real.exp_log hp, weight, Real.exp_le_exp, le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
