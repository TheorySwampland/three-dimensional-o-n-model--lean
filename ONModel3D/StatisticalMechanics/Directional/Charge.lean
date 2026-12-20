module

public import ONModel3D.StatisticalMechanics.Directional.Stability
public import ONModel3D.StatisticalMechanics.Directional.Conditional
public import ONModel3D.StatisticalMechanics.Directional.PriorRate
public import ONModel3D.StatisticalMechanics.Directional.Logarithm
public import ONModel3D.StatisticalMechanics.Directional.Scale
public import ONModel3D.StatisticalMechanics.Directional.Window

/-! The single-site log-density comparison and its chain rule for a
window. Earlier reads are frozen to the same values on both sides,
as in ising-ii/random.md, lines 110–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}

def toll (B : Finset Site) (i : Site) (z : M.Record) :=
  if adjacent i ⊆ B then Real.exp (2*(12*β)) * M.price B (adjacent i) z else 2*(12*β)

def charge (B S : Finset Site) (z : M.Record) := ∑ i ∈ S, M.toll B i z

theorem charge_nonneg (hb : 0 ≤ β) (B S : Finset Site) (z : M.Record) : 0 ≤ M.charge B S z := by
  refine Finset.sum_nonneg fun i _ => ?_
  unfold toll
  split
  · exact mul_nonneg (Real.exp_pos _).le (M.price_nonneg hb B _ z)
  · positivity

theorem charge_depends (B S : Finset Site) : DependsOn (M.charge B S) (B : Set Site) := by
  intro v w h
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [toll,M.price_depends B (adjacent i) h]

theorem marginal_mem (hb : 0 ≤ β) (hi : i ∈ U) (z : M.Record) (b : Boundary N)
    (σ : SpinConfiguration N) (s : Spin N) :
    (M.marginal hi z b σ).val s ∈ Set.Icc (Real.exp (-(12*β)) * M.base (z i) s)
      (Real.exp (12*β) * M.base (z i) s) := by
  rw [M.marginal_local]
  exact M.mean_mem U z b σ (M.localValue_continuous _ _ _ _ _) (M.localValue_mem hb U z b i s)

theorem log_marginal (hb : 0 ≤ β) (hu : U ⊆ B) (hi : i ∈ U) (z : M.Record)
    (hfix : ∀ i ∈ U, ∀ j ∈ B, j ∉ U → b (i,j) = b' (i,j))
    (σ : SpinConfiguration N) (s : Spin N) :
    |Real.log ((M.marginal hi z b σ).val s) - Real.log ((M.marginal hi z b' σ).val s)| ≤
      M.toll B i z := by
  have h := M.marginal_mem hb hi z b σ s
  have h' := M.marginal_mem hb hi z b' σ s
  unfold toll
  split
  · rename_i ha
    refine log_le_price (M.base_pos _ _) h.1 h'.1 ?_
    rw [M.marginal_local,M.marginal_local,← M.localValue_eq hi ha z hfix s]
    exact M.mean_difference (fun _ hf hd hr => M.stability hb hu z hfix σ hf hd hr)
      (M.localValue_continuous _ _ _ _ _) (M.localValue_depends U z b i s)
      (mul_pos (Real.exp_pos _) (M.base_pos _ _))
      (fun τ => ⟨(M.localValue_pos _ _ _ _ _ _).le,(M.localValue_mem hb U z b i s τ).2⟩)
  · exact log_le_double (M.base_pos _ _) h h'

theorem log_reading (hb : 0 ≤ β) (hu : U ⊆ B) (hs : S ⊆ U) (z : M.Record)
    (hfix : ∀ i ∈ U, ∀ j ∈ B, j ∉ U → b (i,j) = b' (i,j)) (σ : SpinConfiguration N) :
    |Real.log (M.reading U S z b σ) - Real.log (M.reading U S z b' σ)| ≤ M.charge B S z := by
  induction S using Finset.induction_on generalizing U b b' with
  | empty => simp [M.reading_empty,charge]
  | @insert i T hi ih =>
    have h₀ := hs (Finset.mem_insert_self i T)
    have ht : T ⊆ U.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hj hi,hs (Finset.mem_insert_of_mem hj)⟩
    have hp : ∀ x ∈ U.erase i, ∀ y ∈ B, y ∉ U.erase i →
        pin b i (σ i) (x,y) = pin b' i (σ i) (x,y) := by
      intro x hx y hy h
      by_cases e : y = i
      · simp [pin,e]
      · simp only [pin,ite_eq_right e]
        exact hfix x (Finset.mem_of_mem_erase hx) y hy (fun t => h (Finset.mem_erase.mpr ⟨e,t⟩))
    rw [M.reading_step h₀ (Finset.mem_insert_self _ _) z b,
      M.reading_step h₀ (Finset.mem_insert_self _ _) z b',Finset.erase_insert hi,
      Real.log_mul ((M.marginal h₀ z b σ).pos _).ne' (M.reading_pos _ _ _ _ _).ne',
      Real.log_mul ((M.marginal h₀ z b' σ).pos _).ne' (M.reading_pos _ _ _ _ _).ne',
      add_sub_add_comm,charge,Finset.sum_insert hi]
    exact (abs_add_le _ _).trans (add_le_add (M.log_marginal hb hu h₀ z hfix σ _)
      (ih ((Finset.erase_subset _ _).trans hu) ht hp))

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
