module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Point

/-! The full-box position cost shared by the signed differences and the mirror
estimate. The unshifted frame tests all ordinary labels in a block, with the
possible fixed insertion treated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset Model Table.Layer

variable {ι : Type} {x : ι → Site} {M L ε ρ : ℝ} {J t : ℕ}

/-- The frame using only pair differences, with the layer ratio allowed to be real. -/
def fullFrame (M L ε : ℝ) (x : ι → Site) : Frame ι :=
  ⟨x, fun _ _ => True, fun l => M^l, fun l => Apart x ∅ (gap M L ε l)⟩

/-- The position integral without either of the optional thickness constraints. -/
def fullEnergy [Fintype ι] (L : ℝ) (x : ι → Site) : ℝ :=
  Table.Position.energy (rows fun _ _ => False) (offset (fun _ _ => False) 0) L (position x)

/-- Rank cost of one copy, before summing over positions. -/
def fullPrice [Fintype ι] (L : ℝ) (x : ι → Site) : ℝ :=
  Real.exp ((1 - 1/10^4) * fullEnergy L x / 2)

theorem fullPrice_sq [Fintype ι] (L : ℝ) (x : ι → Site) :
    fullPrice L x ^ 2 = Real.exp ((1 - 1/10^4) * fullEnergy L x) := by
  rw [fullPrice, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

variable [DecidableEq ι]

/-- The nine projection tests apply also in a block containing the fixed
insertion when the test ignores that insertion. -/
theorem blocked_active {g : ℝ} {C : Finset (Option ι)} {i : ι} (h : ¬ Apart x ∅ g C i) (a : Fin 9) :
    ∃ k, k ≠ i ∧ some k ∈ C ∧
      |pair a (point (position x) i - point (position x) k)| ≤ g := by
  have h' : ¬ Apart x ∅ g (C.erase none) i := by
    rintro ⟨n,hn,hs,-⟩
    exact h ⟨n,hn,fun k hk hC => hs k hk (mem_erase.mpr ⟨by simp,hC⟩),fun _ => .inl (by simp)⟩
  obtain ⟨k,hk,hC,hg⟩ := blocked (notMem_erase _ _) h' a
  exact ⟨k,hk,(mem_erase.mp hC).2,hg⟩

variable [Fintype ι] {D : Finset (Finset (Option ι))}

variable {s : State ι}

/-- The common estimate for a family of blocks. A block with a fixed insertion
meets the outside of every site cluster by that insertion alone. -/
theorem full_cost (hM : 15 ≤ M) (hd : (Fintype.card ι : ℝ) ≤ M) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1/10^6) (hL : 1 ≤ L) (hJ : ∀ j ∈ Icc 1 J, upper M L ε 11 j ≤ L)
    (hD : Family D) (hc : ∀ i, ∃ C ∈ D, some i ∈ C)
    (hw : 1 ≤ J → ∀ C ∈ D, none ∈ C ∨ ∃ i j c, some i ∈ C ∧ some j ∈ C ∧
      M^J < |(x i c : ℝ) - x j c|) (hr : Reach (fullFrame M L ε x) 0 J (initial D) t s) :
    cost M L ρ ε J t s ≤ M^(50*Fintype.card ι) * fullPrice L x := by
  have hM1 : 1 ≤ M := by linarith
  have hB := cost_active (K := fullFrame M L ε x) (mask := fun _ _ => False) (τ := 0) (Λ := 1)
    hM hd hρ0 hρ hε hε1 hL hJ univ (by simp) (by simp) (fun _ _ => trivial) (fun _ => rfl)
    (fun _ _ _ _ _ _ _ hf => blocked_active hf) hD hc hw hr
  have hh : 2 * Real.log (cost M L ρ ε J t s) ≤
      (1 - 1/10^4) * fullEnergy L x + 100 * Fintype.card ι * Real.log M :=
    (le_add_of_nonneg_right (mul_nonneg (Real.log_nonneg hM1)
      (mul_nonneg (thin_nonneg (univ : Finset ι)) (Nat.cast_nonneg _)))).trans hB
  have hm := one_pos.trans_le hM1
  have hp : 0 < cost M L ρ ε J t s := by unfold cost; positivity
  rw [← Real.exp_log hp, fullPrice, ← Real.exp_log (pow_pos hm (50 * Fintype.card ι)),
    ← Real.exp_add, Real.log_pow]
  apply Real.exp_le_exp.2
  push_cast
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
