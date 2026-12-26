module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Full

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
      |Count.pair a (Count.point (Count.position x) i - Count.point (Count.position x) k)| ≤ g :=
  Count.blocked_active h a

variable [Fintype ι] {D : Finset (Finset (Option ι))}

/-- Energy of the table of projected pair differences. -/
def energy (L : ℝ) (x : ι → Site) : ℝ :=
  Count.fullEnergy L x

/-- Every block initially crosses any stable cluster that it meets. -/
def Wide (M L : ℝ) (D : Finset (Finset (Option ι))) (x : ι → Site) : Prop :=
  M ≤ L → ∀ C ∈ D, none ∈ C ∨ ∃ u v c, some u ∈ C ∧ some v ∈ C ∧ L < |(x u c : ℝ) - x v c|

/-- The rank part of the bound for one, unsquared, term. -/
def weight (M L : ℝ) (x : ι → Site) : ℝ :=
  M ^ (50 * Fintype.card ι) * Count.fullPrice L x

omit [DecidableEq ι] in
theorem weight_sq {M L : ℝ} (_hM : 0 < M) (x : ι → Site) :
    weight M L x ^ 2 = Real.exp ((1 - 1/10^4) * energy L x) * M ^ (100 * Fintype.card ι) := by
  rw [weight, mul_pow, Count.fullPrice_sq, ← pow_mul, mul_comm,
    show 50 * Fintype.card ι * 2 = 100 * Fintype.card ι by ring]
  rfl

theorem cost_weight (hM : 15 ≤ (P.M:ℝ)) (hd : (Fintype.card ι : ℝ) ≤ P.M)
    (hρ₀ : 0 ≤ P.ρ) (hρ : P.ρ ≤ 1.0001) (hε : 0 ≤ P.ε) (hε' : P.ε ≤ 1/10^6)
    (hL : 1 ≤ P.L) (hJ : ∀ l ∈ Icc 1 P.J, upper P.M P.L P.ε 11 l ≤ P.L)
    (hJL : (P.M:ℝ)^P.J ≤ P.L) (hD : Family D) (hc : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hw : Wide P.M P.L D x) {t : ℕ} {s : State ι} (hs : Reach (frame P x ∅) 0 P.J (initial D) t s) :
    cost P.M P.L P.ρ P.ε P.J t s ≤ weight P.M P.L x := by
  have hM1 : 1 ≤ (P.M:ℝ) := by linarith
  refine Count.full_cost (x := x) hM hd hρ₀ hρ hε hε' hL hJ hD hc ?_ hs
  intro hj C hC
  have hML : (P.M:ℝ) ≤ P.L := (le_self_pow₀ hM1 (by omega)).trans hJL
  rcases hw hML C hC with h | ⟨u,v,c,hu,hv,h⟩
  · exact .inl h
  exact .inr ⟨u,v,c,hu,hv,hJL.trans_lt h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
